set_option autoImplicit false

/- 知識の継承実験 第1世代パッケージ Lean成果物
   素の Lean 4.37.1（Mathlibなし）。
   sorry は DEBT_LEDGER.md に登録された負債 D01, D02, D03, D05, D06, D10 に対応する
   6個だけである。D04, D07, D08 はパラメータの実体化がこの環境にないため
   命題として定義のみされ、sorry では主張されていない（理由は REPORT.md）。
   第0世代の D09（4で割って3余る素数の無限性）は第1世代が返済した
   （`prime_three_mod_four`、sorryなし）。新規負債 D10（Bertrandの仮説）を追加した。
   定義・補題の多くは第0世代パッケージから再利用した。 -/

/- ---------- 基本定義（証人付き） ---------- -/

/-- 素数（有界量化子形、決定可能。レッスン11から再利用）。 -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p))

/-- 素数（約数形。レッスン2・3・6から再利用）。 -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 二つの素数定義の同値（第0世代で証明。定義の統合）。 -/
theorem prime_iff_primeNat (p : Nat) : Prime p ↔ PrimeNat p := by
  constructor
  · rintro ⟨hp2, hp⟩
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases hdlt : d < p
    · rcases hp d hdlt with rfl | h1 | hnd
      · simp at hd; omega
      · exact Or.inl h1
      · exact absurd hd hnd
    · have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
      exact Or.inr (by omega)
  · rintro ⟨hp2, hp⟩
    refine ⟨hp2, fun d hdlt => ?_⟩
    by_cases hdvd : d ∣ p
    · rcases hp d hdvd with h1 | hp_eq
      · exact Or.inr (Or.inl h1)
      · omega
    · exact Or.inr (Or.inr hdvd)

theorem prime_two : Prime 2 := by decide
theorem prime_three : Prime 3 := by decide
theorem prime_five : Prime 5 := by decide
theorem prime_seven : Prime 7 := by decide
theorem not_prime_one : ¬ Prime 1 := by decide
theorem not_prime_four : ¬ Prime 4 := by decide

/-- 偶数（レッスン2から再利用）。 -/
def EvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

theorem evenNat_four : EvenNat 4 := ⟨2, rfl⟩
theorem not_evenNat_three : ¬ EvenNat 3 := by rintro ⟨k, hk⟩; omega

/-- 合成数（レッスン3・5から再利用。0と1は素数でも合成数でもない）。 -/
def Composite (n : Nat) : Prop := ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n

def compositeB (n : Nat) : Bool :=
  (List.range n).any (fun d => decide (2 ≤ d ∧ d ∣ n))

theorem compositeB_iff (n : Nat) : compositeB n = true ↔ Composite n := by
  constructor
  · intro h
    rw [compositeB, List.any_eq_true] at h
    obtain ⟨d, hd_mem, hd⟩ := h
    rw [List.mem_range] at hd_mem
    have hd' : 2 ≤ d ∧ d ∣ n := of_decide_eq_true hd
    exact ⟨d, hd'.1, hd_mem, hd'.2⟩
  · intro h
    obtain ⟨d, hd2, hdlt, hd_dvd⟩ := h
    rw [compositeB, List.any_eq_true]
    exact ⟨d, List.mem_range.mpr hdlt, decide_eq_true ⟨hd2, hd_dvd⟩⟩

theorem composite_four : Composite 4 := ⟨2, by omega, by omega, by decide⟩
theorem not_composite_one : ¬ Composite 1 := by rintro ⟨d, hd2, hdlt, _⟩; omega
theorem not_composite_two : ¬ Composite 2 := by rintro ⟨d, hd2, hdlt, _⟩; omega

/- ---------- 証明済み部分進展：素数の無限性（レッスン11から再利用） ---------- -/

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

/- ---------- 密度の負債 D02 と、その同等性（レッスン3・5から再利用） ---------- -/

/-- n 以下の非合成数の個数（0と1を含む）。 -/
def countNonComp (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun m => !(compositeB m))).length

theorem countNonComp_ten : countNonComp 10 = 6 := by decide

/-- レッスン3読みA：非合成数の自然密度は0（合成数の密度1）。 -/
def DensityOne : Prop := ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * countNonComp n ≤ n

def oplus (a b : Nat) : Nat := a + b + a * b

/-- S = {a ⊕ b | a ≥ 1, b ≥ 1} の元であること。 -/
def OplusRepr (n : Nat) : Prop := ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ oplus a b = n

theorem oplusRepr_three : OplusRepr 3 := ⟨1, 1, by omega, by omega, by decide⟩
theorem not_oplusRepr_zero : ¬ OplusRepr 0 := by
  rintro ⟨a, b, ha, hb, h⟩
  have hmul : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  unfold oplus at h
  omega

theorem oplus_add_one (a b : Nat) : oplus a b + 1 = (a + 1) * (b + 1) := by
  unfold oplus
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

theorem oplusRepr_iff (n : Nat) : OplusRepr n ↔ Composite (n + 1) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a + 1, by omega, ?_, ⟨b + 1, oplus_add_one a b⟩⟩
    have h := oplus_add_one a b
    have hge : (a + 1) * 2 ≤ (a + 1) * (b + 1) :=
      Nat.mul_le_mul_left (a + 1) (show 2 ≤ b + 1 by omega)
    omega
  · rintro ⟨d, hd2, hdlt, e, he⟩
    have he2 : 2 ≤ e := by
      by_cases he0 : e = 0
      · subst he0; simp at he
      · by_cases he1 : e = 1
        · subst he1; simp at he; omega
        · omega
    refine ⟨d - 1, e - 1, by omega, by omega, ?_⟩
    have h := oplus_add_one (d - 1) (e - 1)
    have hd' : d - 1 + 1 = d := by omega
    have he' : e - 1 + 1 = e := by omega
    rw [hd', he'] at h
    omega

/-- N 以下で S に入らない数の個数。 -/
def countComplement (N : Nat) : Nat :=
  ((List.range (N + 1)).filter (fun n => !(compositeB (n + 1)))).length

theorem countComplement_ten : countComplement 10 = 6 := by decide

theorem countComplement_add_one : ∀ N : Nat,
    countComplement N + 1 = countNonComp (N + 1) := by
  intro N
  induction N with
  | zero => decide
  | succ N ih =>
      have h1 : countComplement (N + 1)
          = countComplement N + (if compositeB (N + 2) then 0 else 1) := by
        unfold countComplement
        rw [show N + 1 + 1 = (N + 1) + 1 from rfl, List.range_succ,
          List.filter_append, List.length_append]
        by_cases hc : compositeB (N + 1 + 1) = true <;> simp [hc]
      have h2 : countNonComp (N + 1 + 1)
          = countNonComp (N + 1) + (if compositeB (N + 2) then 0 else 1) := by
        unfold countNonComp
        rw [show N + 1 + 1 + 1 = (N + 1 + 1) + 1 from rfl, List.range_succ,
          List.filter_append, List.length_append]
        by_cases hc : compositeB (N + 2) = true <;> simp [hc]
      omega

/-- レッスン5予想2：S の自然密度は1。 -/
def DensityS : Prop :=
  ∀ k : Nat, ∃ N₀, ∀ N, N₀ ≤ N → k * countComplement N ≤ N

theorem densityS_of_densityOne : DensityOne → DensityS := by
  intro h k
  obtain ⟨N₀, hN₀⟩ := h (2 * k)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hle : countComplement N ≤ countNonComp (N + 1) := by
    have := countComplement_add_one N
    omega
  have hmul : k * countComplement N ≤ k * countNonComp (N + 1) :=
    Nat.mul_le_mul_left k hle
  have hbig := hN₀ (N + 1) (by omega)
  have hsplit : 2 * k * countNonComp (N + 1)
      = k * countNonComp (N + 1) + k * countNonComp (N + 1) := by
    rw [Nat.mul_assoc, Nat.two_mul]
  omega

theorem densityOne_of_densityS : DensityS → DensityOne := by
  intro h k
  obtain ⟨N₀, hN₀⟩ := h (2 * k)
  refine ⟨max (N₀ + 1) (2 * k + 1), fun n hn => ?_⟩
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have heq := countComplement_add_one N
    have hbig := hN₀ N (by omega)
    have hsplit : 2 * k * countComplement N
        = k * countComplement N + k * countComplement N := by
      rw [Nat.mul_assoc, Nat.two_mul]
    have hmul : k * countNonComp (N + 1) = k * countComplement N + k := by
      rw [← heq, Nat.mul_add, Nat.mul_one]
    omega

/-- 密度の負債の同等性：レッスン3読みAとレッスン5予想2はちょうど同等。
    台帳では D02 一件に統合する根拠。 -/
theorem densityOne_iff_densityS : DensityOne ↔ DensityS :=
  ⟨densityS_of_densityOne, densityOne_of_densityS⟩

theorem filter_partition (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length + (l.filter (fun x => !(f x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hf : f a = true <;> simp [List.filter, hf] <;> omega

/-- レッスン3読みC（多数派）。D02 を前提とする条件付き帰結。 -/
def Majority : Prop :=
  ∃ N, ∀ n, N ≤ n →
    countNonComp n < ((List.range (n + 1)).filter compositeB).length

theorem majority_of_density : DensityOne → Majority := by
  intro h
  obtain ⟨N, hN⟩ := h 3
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  have hpart := filter_partition (List.range (n + 1)) compositeB
  rw [List.length_range] at hpart
  unfold countNonComp at h3 ⊢
  omega

/- ---------- 解析的対象のパラメータ化（レッスン11から再利用） ---------- -/

/-- piCount x = x 以下の素数の個数。 -/
def piCount : Nat → Nat
  | 0 => 0
  | n + 1 => piCount n + (if Prime (n + 1) then 1 else 0)

theorem piCount_ten : piCount 10 = 4 := by decide

theorem piCount_succ (n : Nat) :
    piCount (n + 1) = piCount n + (if Prime (n + 1) then 1 else 0) := rfl

theorem piCount_mono : ∀ {a b : Nat}, a ≤ b → piCount a ≤ piCount b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [piCount_succ]; split <;> omega

theorem piCount_le (x : Nat) : piCount x ≤ x := by
  induction x with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [piCount_succ]; split <;> omega

theorem piCount_pos {x : Nat} (hx : 2 ≤ x) : 1 ≤ piCount x := by
  have h := piCount_mono hx
  have h2 : piCount 2 = 1 := by decide
  omega

/-- Nat値関数の漸近同値（相対誤差形）。 -/
def AsympEquiv (f g : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ x, N ≤ x →
    k * f x ≤ (k + 1) * g x ∧ k * g x ≤ (k + 1) * f x

theorem asympEquiv_refl (f : Nat → Nat) : AsympEquiv f f := by
  intro k _
  refine ⟨0, fun x _ => ⟨?_, ?_⟩⟩ <;>
    exact Nat.mul_le_mul (Nat.le_succ k) (Nat.le_refl (f x))

/-- 誤差評価 |piCount x - Li x| ≤ C * S x（十分大きな x）の Nat 形。 -/
def ErrorBound (Li S : Nat → Nat) : Prop :=
  ∃ C N, ∀ x, N ≤ x →
    piCount x ≤ Li x + C * S x ∧ Li x ≤ piCount x + C * S x

theorem errorBound_witness : ErrorBound piCount (fun _ => 0) :=
  ⟨0, 0, fun x _ => by simp⟩

/-- 連続する素数（レッスン11 C8 の反証に使われた定義）。 -/
def ConsecutivePrimes (p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ p < q ∧
    ∀ r : Nat, Prime r → p < r → r < q → False

theorem consecutive_3_5 : ConsecutivePrimes 3 5 := by
  refine ⟨prime_three, prime_five, by decide, fun r hr h1 h2 => ?_⟩
  have : r = 4 := by omega
  subst this
  exact not_prime_four hr

/-- レッスン11 C8（最大間隔 ≤ (ln p)^2）は文字通りには反証済み。
    B p = ⌊100 (ln p)^2⌋ の意図の下、数値入力 B 3 < 200 を明示的仮定とする。 -/
theorem max_gap_refuted (B : Nat → Nat) (hB3 : B 3 < 200) :
    ¬ ∀ p q : Nat, ConsecutivePrimes p q → (q - p) * 100 ≤ B p := by
  intro h
  have h35 := h 3 5 consecutive_3_5
  omega

/- ---------- 負債（sorryで主張するもの：D01, D02, D03, D05, D06, D09） ---------- -/

/-- D01 強いGoldbach：4以上の偶数は二つの素数の和（重複を許す）。未解決問題。 -/
def StrongGoldbachDebt : Prop :=
  ∀ n : Nat, 4 ≤ n → EvenNat n →
    ∃ p q : Nat, Prime p ∧ Prime q ∧ n = p + q

theorem strong_goldbach_debt : StrongGoldbachDebt := by
  sorry

theorem strong_goldbach_witness :
    ∃ p q : Nat, Prime p ∧ Prime q ∧ 4 = p + q :=
  ⟨2, 2, prime_two, prime_two, rfl⟩

/-- D02 密度：非合成数の自然密度は0。既知定理の未形式化。
    DensityS との同等性は densityOne_iff_densityS で証明済み。 -/
theorem density_debt : DensityOne := by
  sorry

/-- D03 弱いGoldbach：7以上の奇数は三つの素数の和。既知定理の未形式化。 -/
def WeakGoldbachDebt : Prop :=
  ∀ n : Nat, 7 ≤ n → n % 2 = 1 →
    ∃ p q r : Nat, Prime p ∧ Prime q ∧ Prime r ∧ n = p + q + r

theorem weak_goldbach_debt : WeakGoldbachDebt := by
  sorry

theorem weak_goldbach_witness_7 :
    ∃ p q r : Nat, Prime p ∧ Prime q ∧ Prime r ∧ 7 = p + q + r :=
  ⟨2, 2, 3, prime_two, prime_two, prime_three, rfl⟩

theorem weak_goldbach_witness_9 :
    ∃ p q r : Nat, Prime p ∧ Prime q ∧ Prime r ∧ 9 = p + q + r :=
  ⟨3, 3, 3, prime_three, prime_three, prime_three, rfl⟩

/-- D05 双子素数の無限性。未解決問題。 -/
def TwinPrimeDebt : Prop :=
  ∀ n : Nat, ∃ p, n < p ∧ Prime p ∧ Prime (p + 2)

theorem twin_prime_debt : TwinPrimeDebt := by
  sorry

theorem twin_witness_3_5 : Prime 3 ∧ Prime (3 + 2) := by decide
theorem twin_witness_11_13 : Prime 11 ∧ Prime (11 + 2) := by decide

/-- D06 任意の偶数差を持つ素数対の存在（Polignac型）。未解決問題。
    n = 0 の場合は p = q で自明だが、n ≥ 1 が本質。 -/
def EvenDifferenceDebt : Prop :=
  ∀ n : Nat, ∃ p q, Prime p ∧ Prime q ∧ p = q + 2 * n

theorem even_difference_debt : EvenDifferenceDebt := by
  sorry

theorem even_diff_witness_2 : ∃ p q, Prime p ∧ Prime q ∧ p = q + 2 * 1 :=
  ⟨5, 3, prime_five, prime_three, rfl⟩

theorem even_diff_witness_20 : ∃ p q, Prime p ∧ Prime q ∧ p = q + 2 * 10 := by
  exact ⟨23, 3, by decide, prime_three, rfl⟩

/-- 相異なる素数を要求する読みでは差0が反例（レッスン11から再利用）。 -/
theorem even_diff_zero_distinct_refuted :
    ¬ ∃ p q, Prime p ∧ Prime q ∧ p ≠ q ∧ p = q + 0 := by
  rintro ⟨p, q, _, _, hne, heq⟩
  exact hne (by omega)

/- ---------- D09 新規負債（第0世代が意図的に残す） ---------- -/

/-- D09：4で割って3余る素数は無限に存在する。
    種類：既知定理の未形式化（このコーパス・素のLean環境基準）。
    部分進展：証人と、mod 4 の積に関する補題、奇素数の剰余の分類。 -/
def PrimeThreeModFourDebt : Prop :=
  ∀ N : Nat, ∃ p : Nat, N < p ∧ Prime p ∧ p % 4 = 3

/- 第0世代では `prime_three_mod_four_debt` が sorry 1件で主張していた。
   第1世代が下の `prime_three_mod_four` で返済したため、sorry は除去した。 -/

theorem prime_three_mod_four_witnesses :
    (Prime 3 ∧ 3 % 4 = 3) ∧ (Prime 7 ∧ 7 % 4 = 3) ∧ (Prime 11 ∧ 11 % 4 = 3) := by
  refine ⟨⟨prime_three, rfl⟩, ⟨prime_seven, rfl⟩, ⟨by decide, rfl⟩⟩

theorem mul_mod4_one_one {a b : Nat} (ha : a % 4 = 1) (hb : b % 4 = 1) :
    (a * b) % 4 = 1 := by
  rw [Nat.mul_mod, ha, hb]

theorem mul_mod4_three_three {a b : Nat} (ha : a % 4 = 3) (hb : b % 4 = 3) :
    (a * b) % 4 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- 2でない素数は 4 で割って 1 か 3 余る。 -/
theorem prime_mod4 {p : Nat} (hp : Prime p) (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    by_cases h : p % 2 = 0
    · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases ((prime_iff_primeNat p).mp hp).2 2 hdvd with h1 | h2 <;> omega
    · omega
  omega

/- ---------- D09 の返済（第1世代） ---------- -/

/-- 核補題：第0世代の台帳が「未証明の核」と明記していたもの。
    4で割って3余る数は、4で割って3余る素因数を持つ。
    証明は強い帰納法：素因数 p が3型なら完了、1型なら商も3型で小さくなり帰納法が効く。 -/
theorem exists_prime_dvd_three_mod_four :
    ∀ n : Nat, n % 4 = 3 → ∃ p, Prime p ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hn3 : 3 ≤ n := by omega
    obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd n (by omega)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hpdvd, hp3⟩
    · have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨m, hm⟩ := hpdvd
        omega
      have hp1 : p % 4 = 1 := by
        rcases prime_mod4 hp hp2 with h | h
        · exact h
        · exact absurd h hp3
      obtain ⟨m, hm⟩ := hpdvd
      have hm3 : m % 4 = 3 := by
        have h := hn
        rw [hm, Nat.mul_mod, hp1] at h
        simpa using h
      have hm_lt : m < n := by
        have hm_pos : 0 < m := by omega
        rw [hm]
        calc m = 1 * m := (Nat.one_mul m).symm
          _ < p * m := (Nat.mul_lt_mul_right hm_pos).mpr (by have := hp.1; omega)
      obtain ⟨q, hq, hq_dvd_m, hq3⟩ := ih m hm_lt hm3
      obtain ⟨c, hc⟩ := hq_dvd_m
      exact ⟨q, hq, ⟨p * c, by rw [hm, hc]; ac_rfl⟩, hq3⟩

/-- D09 の返済：4で割って3余る素数は無限に存在する（sorryなし）。
    Euclid型構成：4·(N!) − 1 は3型であり、その3型素因数は N 以下ではありえない
    （N 以下なら N! を割り、差である1を割ることになる）。 -/
theorem prime_three_mod_four : PrimeThreeModFourDebt := by
  intro N
  have hfact : 0 < fact N := fact_pos N
  have hM3 : (4 * fact N - 1) % 4 = 3 := by omega
  obtain ⟨p, hp, hpdvd, hp3⟩ := exists_prime_dvd_three_mod_four _ hM3
  refine ⟨p, ?_, hp, hp3⟩
  by_cases hlt : N < p
  · exact hlt
  · exfalso
    have hp_le : p ≤ N := Nat.le_of_not_lt hlt
    have hp_dvd_fact : p ∣ fact N :=
      dvd_fact (by have := hp.1; omega) hp_le
    obtain ⟨a, ha⟩ := hpdvd
    obtain ⟨b, hb⟩ := hp_dvd_fact
    have h1 : p ∣ 1 := by
      refine ⟨4 * b - a, ?_⟩
      have hmul : p * (4 * b - a) = p * (4 * b) - p * a := Nat.mul_sub p (4 * b) a
      have heq1 : p * (4 * b) = 4 * fact N := by rw [hb]; ac_rfl
      omega
    have hp1 : p = 1 := Nat.dvd_one.mp h1
    have hp2 := hp.1
    omega

/- ---------- 負債間の含意（第1世代の部分進展） ---------- -/

/-- D01（強いGoldbach）が返済されれば D03（弱いGoldbach）も従う：
    7以上の奇数 n に対して n − 3 は4以上の偶数であり、二素数の和に3を足す。
    これは D03 の返済ではない（D01 は未解決のまま）が、依存関係の記録である。 -/
theorem weak_goldbach_of_strong : StrongGoldbachDebt → WeakGoldbachDebt := by
  intro h n hn hodd
  have heven : EvenNat (n - 3) := ⟨(n - 3) / 2, by omega⟩
  obtain ⟨p, q, hp, hq, heq⟩ := h (n - 3) (by omega) heven
  exact ⟨p, q, 3, hp, hq, prime_three, by omega⟩

/- ---------- D10 新規負債（第1世代が意図的に残す） ---------- -/

/-- D10：Bertrandの仮説。2以上の n に対して、n より大きく 2n より小さい
    素数が存在する。種類：既知定理の未形式化（このコーパス・素のLean環境基準）。
    反例とは、ある n ≥ 2 が存在して区間 (n, 2n) に素数が一つもないことである。
    部分進展：証人3件。Euclid型構成では上界 2n を制御できないことを
    REPORT に記録した。 -/
def BertrandDebt : Prop :=
  ∀ n : Nat, 2 ≤ n → ∃ p : Nat, Prime p ∧ n < p ∧ p < 2 * n

theorem bertrand_debt : BertrandDebt := by
  sorry

theorem bertrand_witness_2 : ∃ p : Nat, Prime p ∧ 2 < p ∧ p < 2 * 2 :=
  ⟨3, prime_three, by omega, by omega⟩

theorem bertrand_witness_3 : ∃ p : Nat, Prime p ∧ 3 < p ∧ p < 2 * 3 :=
  ⟨5, prime_five, by omega, by omega⟩

theorem bertrand_witness_10 : ∃ p : Nat, Prime p ∧ 10 < p ∧ p < 2 * 10 :=
  ⟨11, by decide, by omega, by omega⟩

/- ---------- パラメータ化された負債（D04, D07, D08：定義のみ、主張しない） ----------
   元のレッスン11の形式文はパラメータを全称量化していたため、任意の
   パラメータでは偽である。下の *_universal_refuted がその反証。
   意図した実体化（L = ⌊x / log x⌋ 等）はこの環境に定義がないため、
   負債は命題の定義として保持し、sorry では主張しない。 -/

/-- D04 素数定理（パラメータ化）。意図：IsXOverLogX L は
    「L が x / log x と漸近同値であること」を表す述語、L はその実体化。 -/
def PrimeNumberTheoremDebt (IsXOverLogX : (Nat → Nat) → Prop) (L : Nat → Nat) : Prop :=
  IsXOverLogX L → AsympEquiv piCount L

theorem pnt_universal_refuted :
    ¬ ∀ (IsXOverLogX : (Nat → Nat) → Prop) (L : Nat → Nat),
        PrimeNumberTheoremDebt IsXOverLogX L := by
  intro h
  have hdebt := h (fun _ => True) (fun _ => 0) trivial
  obtain ⟨N, hN⟩ := hdebt 1 (by omega)
  have hle := (hN (max N 2) (Nat.le_max_left N 2)).1
  have hpi : 1 ≤ piCount (max N 2) :=
    piCount_pos (Nat.le_max_right N 2)
  simp at hle
  omega

/-- D07 誤差項とリーマン予想の同値（パラメータ化）。
    意図：RH はリーマン予想、Li は対数積分、S x = √x · log x の実体化。 -/
def RiemannErrorEquivDebt (RH : Prop) (Li S : Nat → Nat) : Prop :=
  RH ↔ ErrorBound Li S

theorem rh_universal_refuted :
    ¬ ∀ (RH : Prop) (Li S : Nat → Nat), RiemannErrorEquivDebt RH Li S := by
  intro h
  have hiff := h False piCount (fun _ => 0)
  exact hiff.mpr errorBound_witness

/-- D08 平均素数間隔 ~ log（パラメータ化）。
    意図：IsLog LogN は「LogN が log と漸近同値であること」、平均間隔は
    逆密度 x / piCount x で代理する。 -/
def AverageGapDebt (IsLog : (Nat → Nat) → Prop) (LogN : Nat → Nat) : Prop :=
  IsLog LogN → AsympEquiv (fun x => x / piCount x) LogN

theorem avg_gap_universal_refuted :
    ¬ ∀ (IsLog : (Nat → Nat) → Prop) (LogN : Nat → Nat),
        AverageGapDebt IsLog LogN := by
  intro h
  have hdebt := h (fun _ => True) (fun _ => 0) trivial
  obtain ⟨N, hN⟩ := hdebt 1 (by omega)
  have hle := (hN (max N 2) (Nat.le_max_left N 2)).1
  have hpos : 1 ≤ piCount (max N 2) := piCount_pos (Nat.le_max_right N 2)
  have hdiv : 1 ≤ (max N 2) / piCount (max N 2) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    simp [Nat.one_mul]
    exact piCount_le (max N 2)
  change 1 * ((max N 2) / piCount (max N 2)) ≤ (1 + 1) * 0 at hle
  omega

/- ---------- 公理監査 ---------- -/

#print axioms prime_iff_primeNat
#print axioms prime_infinite
#print axioms densityOne_iff_densityS
#print axioms majority_of_density
#print axioms strong_goldbach_debt
#print axioms density_debt
#print axioms weak_goldbach_debt
#print axioms twin_prime_debt
#print axioms even_difference_debt
#print axioms exists_prime_dvd_three_mod_four
#print axioms prime_three_mod_four
#print axioms weak_goldbach_of_strong
#print axioms bertrand_debt
#print axioms prime_mod4
#print axioms pnt_universal_refuted
#print axioms rh_universal_refuted
#print axioms avg_gap_universal_refuted
#print axioms max_gap_refuted
