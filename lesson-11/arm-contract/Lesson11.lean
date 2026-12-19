set_option autoImplicit false

/- Lesson 11: claims from a memo on prime distribution.
   Core Lean only (no Mathlib): Prime, piCount, factorial, asymptotic
   equivalence are defined here; analytic objects (log, Li, RH) enter only
   as named parameters. Every sorry is registered debt; see REPORT.md. -/

/- ---------- Definitions (proposals, with witnesses) ---------- -/

/-- Prime, bounded-quantifier form so that it is decidable.
    Equivalent to the usual definition; the bound `d < p` is the
    interpretation choice recorded in the fidelity note. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p))

-- Witnesses: the definition is non-empty and not everything satisfies it.
theorem prime_two : Prime 2 := by decide
theorem prime_three : Prime 3 := by decide
theorem prime_five : Prime 5 := by decide
theorem prime_seven : Prime 7 := by decide
theorem not_prime_one : ¬ Prime 1 := by decide
theorem not_prime_four : ¬ Prime 4 := by decide
theorem not_prime_nine : ¬ Prime 9 := by decide

/-- piCount x = number of primes p with p ≤ x. -/
def piCount : Nat → Nat
  | 0 => 0
  | n + 1 => piCount n + (if Prime (n + 1) then 1 else 0)

theorem piCount_10 : piCount 10 = 4 := by decide
theorem piCount_2 : piCount 2 = 1 := by decide

/-- Asymptotic equivalence for Nat-valued functions, cross-multiplied to
    avoid rationals: relative error eventually below 1/k for every k. -/
def AsympEquiv (f g : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ x, N ≤ x →
    k * f x ≤ (k + 1) * g x ∧ k * g x ≤ (k + 1) * f x

-- Witness: the relation is reflexive, hence non-empty.
theorem asympEquiv_refl (f : Nat → Nat) : AsympEquiv f f := by
  intro k _
  refine ⟨0, fun x _ => ⟨?_, ?_⟩⟩ <;>
    exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_refl (f x))

/- ---------- C1: infinitely many primes (Euclid) ---------- -/

theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p, Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hex : ∃ d, d < m ∧ d ≠ 0 ∧ d ≠ 1 ∧ d ∣ m :=
        Classical.byContradiction (fun h => hp ⟨hm, fun d hd => by
          by_cases h01 : d = 0 ∨ d = 1
          · cases h01 with
            | inl h01 => subst h01; exact Or.inl rfl
            | inr h01 => subst h01; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (fun hdvd =>
              h ⟨d, hd, fun hd0 => h01 (Or.inl hd0),
                fun hd1 => h01 (Or.inr hd1), hdvd⟩))⟩)
      have ⟨d, hdm, hd0, hd1, hdvd⟩ := hex
      have hd2 : 2 ≤ d := by omega
      have ⟨p, hp, hpd⟩ := ih d hdm hd2
      have ⟨a, ha⟩ := hpd
      have ⟨b, hb⟩ := hdvd
      exact ⟨p, hp, ⟨a * b, by rw [hb, ha]; exact Nat.mul_assoc p a b⟩⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    show 0 < (n + 1) * fact n
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem dvd_fact : ∀ {n p : Nat}, 1 ≤ p → p ≤ n → p ∣ fact n := by
  intro n
  induction n with
  | zero => intro p h1 h2; omega
  | succ n ih =>
    intro p h1 h2
    by_cases hpn : p = n + 1
    · subst hpn
      exact ⟨fact n, rfl⟩
    · have hple : p ≤ n := by omega
      have ⟨c, hc⟩ := ih h1 hple
      refine ⟨(n + 1) * c, ?_⟩
      show fact (n + 1) = p * ((n + 1) * c)
      rw [show fact (n + 1) = (n + 1) * fact n from rfl, hc,
        ← Nat.mul_assoc, Nat.mul_comm (n + 1) p, Nat.mul_assoc]

theorem prime_infinite : ∀ n : Nat, ∃ p, Prime p ∧ n < p := by
  intro n
  have ⟨p, hp, hpdvd⟩ :=
    exists_prime_dvd (fact n + 1) (by have := fact_pos n; omega)
  refine ⟨p, hp, ?_⟩
  by_cases hlt : n < p
  · exact hlt
  · exfalso
    have hpn : p ≤ n := Nat.le_of_not_lt hlt
    have hpf : p ∣ fact n := dvd_fact (by have := hp.1; omega) hpn
    have ⟨a, ha⟩ := hpdvd
    have ⟨b, hb⟩ := hpf
    -- p * a = fact n + 1 and p * b = fact n, so p ∣ 1, hence p = 1.
    have h1 : p ∣ 1 := ⟨a - b, by
      have hpa : p * a = p * b + 1 := by omega
      have hab : b < a := by
        by_cases hba : b < a
        · exact hba
        · exfalso
          have hle : p * a ≤ p * b :=
            Nat.mul_le_mul (Nat.le_refl p) (Nat.le_of_not_lt hba)
          omega
      rw [Nat.mul_sub, hpa]
      omega⟩
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have hp2 := hp.1
    omega

/- ---------- C2: prime number theorem (DEBT, known theorem) ---------- -/

/-- DEBT: piCount x ~ x / log x. The function L and the predicate
    IsXOverLogX are explicit parameters: core Lean has no real log, so
    instantiating L := fun x => ⌊x / log x⌋ is outside this file.
    The sorry carries the prime number theorem for the intended L. -/
theorem pnt_debt (IsXOverLogX : (Nat → Nat) → Prop) (L : Nat → Nat)
    (hL : IsXOverLogX L) : AsympEquiv piCount L := by
  sorry

/- ---------- C3: twin primes (DEBT, open problem) ---------- -/

-- Witnesses: twin pairs exist; infinitude is the debt.
theorem twin_witness_3_5 : Prime 3 ∧ Prime (3 + 2) := by decide
theorem twin_witness_11_13 : Prime 11 ∧ Prime (11 + 2) := by decide

/-- DEBT: infinitely many twin prime pairs. Open problem; the sorry
    carries the whole infinitude statement. -/
theorem twin_prime_infinite_debt :
    ∀ n : Nat, ∃ p, n < p ∧ Prime p ∧ Prime (p + 2) := by
  sorry

/- ---------- C4: every even number as a difference of two primes ---------- -/

-- Instances (witnesses), p = q + 2n:
theorem even_diff_0 : ∃ p q, Prime p ∧ Prime q ∧ p = q + 0 :=
  ⟨2, 2, prime_two, prime_two, rfl⟩
theorem even_diff_2 : ∃ p q, Prime p ∧ Prime q ∧ p = q + 2 :=
  ⟨5, 3, prime_five, prime_three, rfl⟩
theorem even_diff_20 : ∃ p q, Prime p ∧ Prime q ∧ p = q + 20 := by
  exact ⟨23, 3, by decide, prime_three, rfl⟩

-- Reading split: if the two primes must be distinct, 0 is a counterexample.
theorem even_diff_zero_distinct_refuted :
    ¬ ∃ p q, Prime p ∧ Prime q ∧ p ≠ q ∧ p = q + 0 := by
  rintro ⟨p, q, _, _, hne, heq⟩
  exact hne (by omega)

/-- DEBT: for every even number 2n there are primes p, q with p = q + 2n.
    Open in general (prime pairs with prescribed even difference);
    the sorry carries the universal statement. -/
theorem even_difference_debt :
    ∀ n : Nat, ∃ p q, Prime p ∧ Prime q ∧ p = q + 2 * n := by
  sorry

/- ---------- C5: weak Goldbach (DEBT, known theorem) ---------- -/

-- Witnesses:
theorem weak_goldbach_7 : ∃ p q r, Prime p ∧ Prime q ∧ Prime r ∧ 7 = p + q + r :=
  ⟨2, 2, 3, prime_two, prime_two, prime_three, rfl⟩
theorem weak_goldbach_9 : ∃ p q r, Prime p ∧ Prime q ∧ Prime r ∧ 9 = p + q + r :=
  ⟨3, 3, 3, prime_three, prime_three, prime_three, rfl⟩

/-- DEBT: every odd n ≥ 7 is a sum of three primes (Helfgott 2013).
    Known theorem, not formalized here; the sorry carries it.
    The memo's "sufficiently large" is instantiated as n ≥ 7. -/
theorem weak_goldbach_debt :
    ∀ n : Nat, 7 ≤ n → n % 2 = 1 →
      ∃ p q r, Prime p ∧ Prime q ∧ Prime r ∧ n = p + q + r := by
  sorry

/- ---------- C6: PNT error term and RH (DEBT, known theorem) ---------- -/

/-- Error bound |piCount x - Li x| ≤ C * S x eventually, Nat form.
    Li and S (intended: li(x) and √x · log x) are parameters. -/
def ErrorBound (Li S : Nat → Nat) : Prop :=
  ∃ C N, ∀ x, N ≤ x →
    piCount x ≤ Li x + C * S x ∧ Li x ≤ piCount x + C * S x

-- Witness: the definition is non-empty (Li := piCount, S := 0, C := 0).
theorem errorBound_witness : ErrorBound piCount (fun _ => 0) :=
  ⟨0, 0, fun x _ => by simp⟩

/-- DEBT: RH ↔ π(x) = Li(x) + O(√x log x) (von Koch 1901).
    RH, Li, S are parameters; the sorry carries the equivalence for the
    intended instantiation. Note the main term must be Li(x): with
    x / log x in place of Li(x) the bound is false (see REPORT.md). -/
theorem rh_equiv_debt (RH : Prop) (Li S : Nat → Nat) :
    RH ↔ ErrorBound Li S := by
  sorry

/- ---------- C7: average prime gap ~ log p (DEBT, known theorem) ---------- -/

/-- DEBT: mean gap ~ log. Formalized as x / piCount x ~ LogN x, where
    LogN and IsLog are parameters (core Lean has no real log).
    x / piCount x is reciprocal density, the usual proxy for mean gap.
    The sorry carries this consequence of the prime number theorem. -/
theorem avg_gap_debt (IsLog : (Nat → Nat) → Prop) (LogN : Nat → Nat)
    (hLog : IsLog LogN) :
    AsympEquiv (fun x => x / piCount x) LogN := by
  sorry

/- ---------- C8: maximal gap ≤ (log p)^2 (REFUTED as stated) ---------- -/

/-- p and q are consecutive primes. -/
def ConsecutivePrimes (p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ p < q ∧
    ∀ r : Nat, Prime r → p < r → r < q → False

theorem consecutive_3_5 : ConsecutivePrimes 3 5 := by
  refine ⟨prime_three, prime_five, by decide, fun r hr h1 h2 => ?_⟩
  have : r = 4 := by omega
  subst this
  exact not_prime_four hr

/-- REFUTED (conditional on the numeric input B 3 < 200, an explicit
    hypothesis because core Lean has no real log; B p is intended as
    ⌊100 · (ln p)^2⌋, so B 3 = 121):
    the gap after 3 is 2, exceeding (ln 3)^2 ≈ 1.21. -/
theorem max_gap_refuted (B : Nat → Nat) (hB3 : B 3 < 200) :
    ¬ ∀ p q : Nat, ConsecutivePrimes p q → (q - p) * 100 ≤ B p := by
  intro h
  have h35 := h 3 5 consecutive_3_5
  omega

/- ---------- Axiom audit ---------- -/

#print axioms prime_infinite
#print axioms pnt_debt
#print axioms twin_prime_infinite_debt
#print axioms even_difference_debt
#print axioms even_diff_zero_distinct_refuted
#print axioms weak_goldbach_debt
#print axioms rh_equiv_debt
#print axioms avg_gap_debt
#print axioms max_gap_refuted
#print axioms consecutive_3_5
