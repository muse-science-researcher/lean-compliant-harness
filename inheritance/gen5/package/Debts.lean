set_option autoImplicit false

/- 知識の継承実験 第4世代パッケージ Lean成果物
   素の Lean 4.37.1（Mathlibなし）。
   sorry は DEBT_LEDGER.md に登録された負債 D01, D02, D03, D05, D06, D10, D13 に対応する
   7個だけである。D04, D07, D08 はパラメータの実体化がこの環境にないため
   命題として定義のみされ、sorry では主張されていない（理由は REPORT.md）。
   第0世代の D09（4で割って3余る素数の無限性）は第1世代が返済した
   （`prime_three_mod_four`、sorryなし）。第2世代の D11（Wilsonの定理）は
   第3世代が返済した（`wilson_proved`、sorryなし。逆元との対化による証明）。
   第3世代の D12（Fermatの小定理）は第4世代が返済した
   （`fermat_proved`、sorryなし。置換の積による証明）。
   第1世代の新規負債 D10（Bertrandの仮説）は未返済のまま継承した。
   第4世代の新規負債 D13（4で割って1余る素数の無限性）は
   第5世代が返済した（`prime_one_mod_four`、sorryなし。Euclid型構成）。
   第5世代は新規負債 D14（1型素数の二平方和表示）を追加した。
   あわせて、当初候補だった3で割って1余る素数の無限性は探索の過程で
   証明できてしまったため、証明済み定理 `prime_one_mod_three` として残した。
   定義・補題の多くは前世代パッケージから再利用した。 -/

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

/- ---------- 負債（sorryで主張するもの：D01, D02, D03, D05, D06。D10・D14 は後段） ---------- -/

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


/- ---------- D02 への挑戦（第2世代）：部分進展 ----------
   完全返済（非合成数の密度0）には届かなかった。得たもの：
   (1) countNonComp と piCount の正確な関係による D02 の言い換え（統合材料）、
   (2) D04 のパラメータ化から D02 への条件付き依存の形式化、
   (3) 法6の篩による定量的上界 countNonComp n ≤ n/3 + 9。
   任意に小さい密度比には primorial に対する篩と ∏(1−1/p) → 0 の評価が要り、
   そのインフラはこのパッケージにない（REPORT参照）。 -/

theorem not_composite_of_prime {m : Nat} (hm : Prime m) : ¬ Composite m := by
  rintro ⟨d, hd2, hdlt, hdvd⟩
  rcases hm.2 d hdlt with h | h | h
  · omega
  · omega
  · exact h hdvd

/-- 2以上の数は素数か合成数かどちらかである。 -/
theorem prime_or_composite {m : Nat} (hm : 2 ≤ m) : Prime m ∨ Composite m := by
  by_cases hp : Prime m
  · exact Or.inl hp
  · right
    have hex : ∃ d, d < m ∧ d ≠ 0 ∧ d ≠ 1 ∧ d ∣ m :=
      Classical.byContradiction (fun h => hp ⟨hm, fun d hd => by
        by_cases h01 : d = 0 ∨ d = 1
        · cases h01 with
          | inl h01 => exact Or.inl h01
          | inr h01 => exact Or.inr (Or.inl h01)
        · exact Or.inr (Or.inr (fun hdvd =>
            h ⟨d, hd, fun h0 => h01 (Or.inl h0),
              fun h1 => h01 (Or.inr h1), hdvd⟩))⟩)
    obtain ⟨d, hdlt, hd0, hd1, hdvd⟩ := hex
    exact ⟨d, by omega, hdlt, hdvd⟩

theorem compositeB_false_iff_prime {m : Nat} (hm : 2 ≤ m) :
    compositeB m = false ↔ Prime m := by
  constructor
  · intro h
    rcases prime_or_composite hm with hp | hc
    · exact hp
    · have htrue : compositeB m = true := (compositeB_iff m).mpr hc
      rw [h] at htrue
      simp at htrue
  · intro hp
    by_cases h : compositeB m = true
    · exact absurd ((compositeB_iff m).mp h) (not_composite_of_prime hp)
    · cases hb : compositeB m with
      | false => rfl
      | true => exact absurd hb h

theorem countNonComp_succ (n : Nat) :
    countNonComp (n + 1)
      = countNonComp n + (if compositeB (n + 1) then 0 else 1) := by
  unfold countNonComp
  rw [show n + 1 + 1 = (n + 1) + 1 from rfl, List.range_succ,
    List.filter_append, List.length_append]
  by_cases hc : compositeB (n + 1) = true <;> simp [hc]

theorem countNonComp_le_succ (n : Nat) : countNonComp n ≤ n + 1 := by
  have h := filter_partition (List.range (n + 1)) compositeB
  rw [List.length_range] at h
  unfold countNonComp
  omega

/-- 非合成数（0, 1, 素数）の個数は piCount + 2 に正確に等しい（n ≥ 1）。
    D02 と、D04・D08 で使われる piCount の言語とを接続する。 -/
theorem countNonComp_eq_piCount_add_two :
    ∀ n : Nat, 1 ≤ n → countNonComp n = piCount n + 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn : n = 0
    · subst hn; decide
    · have ih' := ih (by omega)
      rw [countNonComp_succ, piCount_succ, ih']
      by_cases hp : Prime (n + 1)
      · have hb : compositeB (n + 1) = false :=
          (compositeB_false_iff_prime (by omega)).mpr hp
        simp [hb, hp]
      · have hb : compositeB (n + 1) = true := by
          by_cases h : compositeB (n + 1) = true
          · exact h
          · exfalso
            apply hp
            apply (compositeB_false_iff_prime (by omega)).mp
            cases hb' : compositeB (n + 1) with
            | false => rfl
            | true => exact absurd hb' h
        simp [hb, hp]

/-- 密度0の一般形。証人：零関数は密度0、恒等関数は密度0でない。 -/
def DensityZero (f : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * f n ≤ n

theorem densityZero_zero : DensityZero (fun _ => 0) :=
  fun k => ⟨0, fun n _ => by simp⟩

theorem not_densityZero_id : ¬ DensityZero (fun n => n) := by
  intro h
  obtain ⟨N, hN⟩ := h 2
  have hle := hN (max N 1) (Nat.le_max_left N 1)
  simp at hle
  omega

/-- D02 の言い換え：DensityOne は「piCount + 2 の密度0」と同値。
    これは返済ではなく、負債の所在を piCount の言語へ移す統合材料である。 -/
theorem densityOne_iff_densityZero_piCount :
    DensityOne ↔ DensityZero (fun n => piCount n + 2) := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨max N 1, fun n hn => ?_⟩
    have hle := hN n (by omega)
    rw [countNonComp_eq_piCount_add_two n (by omega)] at hle
    exact hle
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨max N 1, fun n hn => ?_⟩
    have hle := hN n (by omega)
    rw [countNonComp_eq_piCount_add_two n (by omega)]
    exact hle

/-- 条件付き依存：piCount が L と漸近同値で、L の密度が0なら D02 が従う。
    意図した実体化 L = ⌊x / log x⌋ は密度0のはずだが、その実体化と
    密度0の証明自体は未供給であり、これは D02 の返済ではない。 -/
theorem densityOne_of_asympEquiv_of_densityZero {L : Nat → Nat}
    (hA : AsympEquiv piCount L) (hD : DensityZero L) : DensityOne := by
  intro k
  obtain ⟨N1, hN1⟩ := hA 1 (by omega)
  obtain ⟨N2, hN2⟩ := hD (4 * k)
  refine ⟨max (max N1 N2) (max (4 * k) 1), fun n hn => ?_⟩
  have hpi : piCount n ≤ 2 * L n := by
    have hle := (hN1 n (by omega)).1
    simpa using hle
  have hL : 4 * k * L n ≤ n := hN2 n (by omega)
  rw [countNonComp_eq_piCount_add_two n (by omega), Nat.mul_add]
  have h1 : k * piCount n ≤ k * (2 * L n) := Nat.mul_le_mul_left k hpi
  have h2 : k * (2 * L n) = 2 * (k * L n) := by ac_rfl
  have h3 : 4 * (k * L n) = 4 * k * L n := by ac_rfl
  omega

/-- 条件付き依存の D04 版：素数定理のパラメータ化命題が意図した実体化の下で
    成り立ち、その実体化の密度が0なら、D02 が従う。含意自体の証明であり、
    D04・D02 のどちらも返済しない。 -/
theorem densityOne_of_pnt_of_densityZero
    {IsXOverLogX : (Nat → Nat) → Prop} {L : Nat → Nat}
    (hP : PrimeNumberTheoremDebt IsXOverLogX L) (hI : IsXOverLogX L)
    (hD : DensityZero L) : DensityOne :=
  densityOne_of_asympEquiv_of_densityZero (hP hI) hD

theorem composite_of_even {m : Nat} (hm : 2 < m) (he : EvenNat m) :
    Composite m := by
  obtain ⟨k, hk⟩ := he
  exact ⟨2, by omega, by omega, ⟨k, hk⟩⟩

theorem composite_of_mod_three {m : Nat} (hm : 3 < m) (h : m % 3 = 0) :
    Composite m :=
  ⟨3, by omega, by omega, Nat.dvd_of_mod_eq_zero h⟩

theorem indicator_eq_zero_of_composite {m : Nat} (h : Composite m) :
    (if compositeB m then 0 else 1) = 0 := by
  have htrue : compositeB m = true := (compositeB_iff m).mpr h
  simp [htrue]

theorem indicator_le_one (m : Nat) : (if compositeB m then 0 else 1) ≤ 1 := by
  by_cases h : compositeB m = true <;> simp [h]

/-- 法6の篩：3以上の n に対して、連続する6数 n+1, ..., n+6 のうち
    非合成数は高々2個（6と互いに素な剰余は1と5のみ）。 -/
theorem countNonComp_six_step {n : Nat} (hn : 3 ≤ n) :
    countNonComp (n + 1 + 1 + 1 + 1 + 1 + 1) ≤ countNonComp n + 2 := by
  have s1 := countNonComp_succ n
  have s2 := countNonComp_succ (n + 1)
  have s3 := countNonComp_succ (n + 1 + 1)
  have s4 := countNonComp_succ (n + 1 + 1 + 1)
  have s5 := countNonComp_succ (n + 1 + 1 + 1 + 1)
  have s6 := countNonComp_succ (n + 1 + 1 + 1 + 1 + 1)
  have i1 := indicator_le_one (n + 1)
  have i2 := indicator_le_one (n + 1 + 1)
  have i3 := indicator_le_one (n + 1 + 1 + 1)
  have i4 := indicator_le_one (n + 1 + 1 + 1 + 1)
  have i5 := indicator_le_one (n + 1 + 1 + 1 + 1 + 1)
  have i6 := indicator_le_one (n + 1 + 1 + 1 + 1 + 1 + 1)
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3
      ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · -- n % 6 = 0
    have z2 : (if compositeB (n+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1) / 2, by omega⟩)
    have z3 : (if compositeB (n+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    have z4 : (if compositeB (n+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1) / 2, by omega⟩)
    have z6 : (if compositeB (n+1+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1+1) / 2, by omega⟩)
    omega
  · -- n % 6 = 1
    have z1 : (if compositeB (n+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1) / 2, by omega⟩)
    have z2 : (if compositeB (n+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    have z3 : (if compositeB (n+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1) / 2, by omega⟩)
    have z5 : (if compositeB (n+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1) / 2, by omega⟩)
    omega
  · -- n % 6 = 2
    have z1 : (if compositeB (n+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    have z2 : (if compositeB (n+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1) / 2, by omega⟩)
    have z4 : (if compositeB (n+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1) / 2, by omega⟩)
    have z6 : (if compositeB (n+1+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1+1) / 2, by omega⟩)
    omega
  · -- n % 6 = 3
    have z1 : (if compositeB (n+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1) / 2, by omega⟩)
    have z3 : (if compositeB (n+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1) / 2, by omega⟩)
    have z5 : (if compositeB (n+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1) / 2, by omega⟩)
    have z6 : (if compositeB (n+1+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    omega
  · -- n % 6 = 4
    have z2 : (if compositeB (n+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1) / 2, by omega⟩)
    have z4 : (if compositeB (n+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1) / 2, by omega⟩)
    have z5 : (if compositeB (n+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    have z6 : (if compositeB (n+1+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1+1) / 2, by omega⟩)
    omega
  · -- n % 6 = 5
    have z1 : (if compositeB (n+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1) / 2, by omega⟩)
    have z3 : (if compositeB (n+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1) / 2, by omega⟩)
    have z4 : (if compositeB (n+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_mod_three (by omega) (by omega))
    have z5 : (if compositeB (n+1+1+1+1+1) then 0 else 1) = 0 :=
      indicator_eq_zero_of_composite (composite_of_even (by omega) ⟨(n+1+1+1+1+1) / 2, by omega⟩)
    omega

/-- 定量的部分進展：非合成数の個数は n/3 + 9 以下。
    密度の上界 1/3 を与えるが、D02（任意の k に対する密度0）には届かない。
    法を大きくすれば定数は下がるが、任意に小さくするには
    primorial の数え上げと ∏(1−1/p) → 0 が要る。 -/
theorem countNonComp_le_div_three_add_nine :
    ∀ n : Nat, countNonComp n ≤ n / 3 + 9 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 11
    · have h := countNonComp_le_succ n
      omega
    · have hstep := countNonComp_six_step (n := n - 6) (by omega)
      rw [show (n - 6) + 1 + 1 + 1 + 1 + 1 + 1 = n from by omega] at hstep
      have hih := ih (n - 6) (by omega)
      omega

/- ---------- D11 新規負債（第2世代が意図的に残す） ---------- -/

/-- D11（返済済み）：Wilsonの定理。素数 p に対して (p−1)! + 1 は p で割り切れる。
    種類：既知定理の未形式化（このコーパス・素のLean環境基準）。
    反例とは、素数 p であって (fact (p−1) + 1) % p ≠ 0 となるものである。
    第2世代時点では合同・逆元のインフラがなく未返済だったが、
    第3世代が逆元のインフラ（Bézout・Euclidの補題・対化の積）を整備して
    返済した（`wilson_proved`）。証人3件と p ≤ 5 の場合の証明も残す。 -/
def WilsonDebt : Prop :=
  ∀ p : Nat, Prime p → (fact (p - 1) + 1) % p = 0

-- 第3世代が返済した。証明はファイル後半の `wilson_proved`。

theorem wilson_witness_2 : (fact (2 - 1) + 1) % 2 = 0 := by decide
theorem wilson_witness_3 : (fact (3 - 1) + 1) % 3 = 0 := by decide
theorem wilson_witness_5 : (fact (5 - 1) + 1) % 5 = 0 := by decide

/-- 部分進展：p ≤ 5 の素数については Wilson の合同式が成り立つ。 -/
theorem wilson_of_prime_le_five {p : Nat} (hp : Prime p) (h : p ≤ 5) :
    (fact (p - 1) + 1) % p = 0 := by
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
    have hp2 := hp.1
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact absurd hp not_prime_four
  · decide


/- ---------- 第3世代：D11 (Wilson) への挑戦 ---------- -/

/-- Bézout の等式の自然数版：gcd は a, b の整数係数一次結合であり、
    符号の場合分けで自然数の等式として書ける。 -/
theorem bezout_nat : ∀ a b : Nat, ∃ u v : Nat,
    u * a = v * b + Nat.gcd a b ∨ v * b = u * a + Nat.gcd a b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, Or.inr ?_⟩
      rw [Nat.gcd_zero_left]
      simp
    · have ha_pos : 0 < a := by omega
      have hmod : b % a < a := Nat.mod_lt b ha_pos
      obtain ⟨u, v, hcase⟩ := ih (b % a) hmod a
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hb : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      rcases hcase with h | h
      · refine ⟨u * (b / a) + v, u, Or.inr ?_⟩
        have h1 : u * b = u * (b / a) * a + u * (b % a) := by
          have h0 : u * b = u * (a * (b / a) + b % a) :=
            congrArg (fun t => u * t) hb
          rw [h0, Nat.mul_add]
          congr 1
          ac_rfl
        rw [hgcd, Nat.add_mul, h1, h]
        omega
      · refine ⟨v + u * (b / a), u, Or.inl ?_⟩
        have h1 : u * b = u * (b / a) * a + u * (b % a) := by
          have h0 : u * b = u * (a * (b / a) + b % a) :=
            congrArg (fun t => u * t) hb
          rw [h0, Nat.mul_add]
          congr 1
          ac_rfl
        rw [hgcd, Nat.add_mul, h1]
        omega

/-- 素数 p で割り切れない a は mod p の逆元を持つ。 -/
theorem exists_inv_mod {p a : Nat} (hp : Prime p) (ha : ¬ p ∣ a) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hp2 := hp.1
  have hgcd : Nat.gcd a p = 1 := by
    have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    have h := (prime_iff_primeNat p).mp hp
    rcases h.2 _ hdvd with h1 | hp_eq
    · exact h1
    · exfalso
      apply ha
      rw [← hp_eq]
      exact Nat.gcd_dvd_left a p
  obtain ⟨u, v, hcase⟩ := bezout_nat a p
  rw [hgcd] at hcase
  rcases hcase with h | h
  · refine ⟨u % p, Nat.mod_lt u (by omega), ?_⟩
    have h1 : (a * (u % p)) % p = (a * u) % p := by
      rw [Nat.mul_mod, Nat.mod_mod]
      exact (Nat.mul_mod a u p).symm
    rw [h1, Nat.mul_comm a u, h]
    have h2 : (v * p + 1) % p = 1 % p := by
      have heq : v * p + 1 = 1 + p * v := by ac_rfl
      rw [heq, Nat.add_mul_mod_self_left]
    rw [h2]
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases hu : u % p = 0
    · exfalso
      have hpu : p ∣ u := Nat.dvd_of_mod_eq_zero hu
      obtain ⟨w, hw⟩ := hpu
      rw [hw] at h
      have hdvd1 : p ∣ 1 := by
        have h' : v * p = p * (w * a) + 1 := by
          rw [h]; ac_rfl
        have hone : (1 : Nat) = v * p - p * (w * a) := by omega
        have hdvd : p ∣ v * p - p * (w * a) :=
          Nat.dvd_sub ⟨v, by ac_rfl⟩ ⟨w * a, rfl⟩
        rwa [← hone] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd1
      omega
    · refine ⟨p - u % p, by
        have hlt := Nat.mod_lt u (by omega : 0 < p)
        omega, ?_⟩
      have hup : u % p < p := Nat.mod_lt u (by omega)
      have h1 : a * (p - u % p) + a * (u % p) = a * p := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have h2 : (a * (u % p)) % p = (p - 1) := by
        have h3 : (a * (u % p)) % p = (a * u) % p := by
          rw [Nat.mul_mod, Nat.mod_mod]
          exact (Nat.mul_mod a u p).symm
        rw [h3, Nat.mul_comm a u]
        have h4 : u * a + 1 = v * p := h.symm
        have h5 : (u * a) % p = p - 1 := by
          have h6 : (u * a + 1) % p = 0 := by
            rw [h4]
            exact Nat.mod_eq_zero_of_dvd ⟨v, by ac_rfl⟩
          have h7 : (u * a) % p < p := Nat.mod_lt _ (by omega)
          have h9 : (u * a + 1) % p = ((u * a) % p + 1) % p := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)]
          rw [h9] at h6
          by_cases hr : (u * a) % p + 1 < p
          · rw [Nat.mod_eq_of_lt hr] at h6
            omega
          · omega
        exact h5
      have h10 : (a * (p - u % p)) % p = 1 := by
        have h11 : (a * (p - u % p) + a * (u % p)) % p = 0 := by
          rw [h1]
          exact Nat.mod_eq_zero_of_dvd ⟨a, by ac_rfl⟩
        rw [Nat.add_mod, h2] at h11
        have h12 : (a * (p - u % p)) % p < p := Nat.mod_lt _ (by omega)
        by_cases hr : (a * (p - u % p)) % p = 0
        · rw [hr, Nat.zero_add,
            Nat.mod_eq_of_lt (show p - 1 < p by omega)] at h11
          omega
        · have hsub : ((a * (p - u % p)) % p + (p - 1)) % p
              = (a * (p - u % p)) % p - 1 := by
            rw [Nat.mod_eq_sub_mod (by omega),
              show (a * (p - u % p)) % p + (p - 1) - p
                  = (a * (p - u % p)) % p - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      exact h10

/-- Euclid の補題：素数が積を割れば、どちらかの因子を割る。 -/
theorem prime_dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨inv, _, hinv⟩ := exists_inv_mod hp ha
    obtain ⟨k, hk⟩ := h
    have h1 : inv * (a * b) = b * (inv * a) := by ac_rfl
    have h2 : (inv * a) % p = 1 := by
      rw [Nat.mul_comm]
      exact hinv
    obtain ⟨q, hq⟩ : ∃ q, inv * a = q * p + 1 := by
      refine ⟨(inv * a) / p, ?_⟩
      have hdiv := Nat.div_add_mod (inv * a) p
      rw [h2] at hdiv
      have hcomm : (inv * a) / p * p = p * ((inv * a) / p) := Nat.mul_comm _ _
      omega
    have h3 : inv * (a * b) = b + (b * q) * p := by
      rw [h1, hq, Nat.mul_add, Nat.mul_one]
      ac_rfl
    rw [hk] at h3
    have h7 : b + p * (b * q) = p * (inv * k) := by
      have h5 : inv * (p * k) = p * (inv * k) := by ac_rfl
      have h6 : (b * q) * p = p * (b * q) := by ac_rfl
      omega
    exact ⟨inv * k - b * q, by
      rw [Nat.mul_sub]
      omega⟩

/-- リストの積。証人：prodList [2, 3] = 6。 -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

theorem prodList_witness : prodList [2, 3] = 6 := by decide
theorem prodList_nil : prodList [] = 1 := rfl

theorem prodList_append (l₁ l₂ : List Nat) :
    prodList (l₁ ++ l₂) = prodList l₁ * prodList l₂ := by
  induction l₁ with
  | nil => simp [prodList]
  | cons x xs ih =>
    show x * prodList (xs ++ l₂) = (x * prodList xs) * prodList l₂
    rw [ih]
    ac_rfl

theorem prodList_erase : ∀ {l : List Nat} {a : Nat}, a ∈ l →
    prodList l = a * prodList (l.erase a) := by
  intro l
  induction l with
  | nil => intro a h; cases h
  | cons x xs ih =>
    intro a h
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head]
      rfl
    · have ha_xs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      have hbeq : ¬(x == a) = true := by simp [hxa]
      rw [List.erase_cons_tail hbeq]
      show x * prodList xs = a * (x * prodList (xs.erase a))
      rw [ih ha_xs]
      ac_rfl

theorem mem_erase_of_ne : ∀ {l : List Nat} {a b : Nat},
    a ∈ l → a ≠ b → a ∈ l.erase b := by
  intro l
  induction l with
  | nil => intro a b h; cases h
  | cons x xs ih =>
    intro a b h hab
    by_cases hxb : x = b
    · subst hxb
      rw [List.erase_cons_head]
      cases h with
      | head => exact absurd rfl hab
      | tail _ h => exact h
    · have hbeq : ¬(x == b) = true := by simp [hxb]
      rw [List.erase_cons_tail hbeq]
      cases h with
      | head => exact List.mem_cons.mpr (Or.inl rfl)
      | tail _ h => exact List.mem_cons_of_mem x (ih h hab)

/-- 対化の積：固定点のない対合で閉じたリストの積は mod p で 1 になる。
    各対 a, f a の積が mod p で 1 であることが前提。 -/
theorem prodList_mod_eq_one_of_pairing {p : Nat} (hp : 2 ≤ p) (f : Nat → Nat) :
    ∀ (n : Nat) (l : List Nat), l.length = n → l.Nodup →
      (∀ a ∈ l, f a ∈ l) → (∀ a ∈ l, f (f a) = a) →
      (∀ a ∈ l, f a ≠ a) → (∀ a ∈ l, (a * f a) % p = 1) →
      (prodList l) % p = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hlen hnodup hclosed hinvol hnofixed hpair
    cases l with
    | nil =>
      show (1 : Nat) % p = 1
      exact Nat.mod_eq_of_lt (by omega)
    | cons a xs =>
      have hnodup_xs : xs.Nodup := (List.nodup_cons.mp hnodup).2
      have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hnodup).1
      have ha_mem : a ∈ a :: xs := List.mem_cons.mpr (Or.inl rfl)
      have hb_mem : f a ∈ a :: xs := hclosed a ha_mem
      have hb_ne : f a ≠ a := hnofixed a ha_mem
      have hb_xs : f a ∈ xs := by
        rcases List.mem_cons.mp hb_mem with h | h
        · exact absurd h hb_ne
        · exact h
      have hlen' : (xs.erase (f a)).length < n := by
        have h1 := List.length_erase_of_mem hb_xs
        simp [List.length_cons] at hlen
        omega
      have hclosed' : ∀ x ∈ xs.erase (f a), f x ∈ xs.erase (f a) := by
        intro x hx
        have hx_xs : x ∈ xs := List.mem_of_mem_erase hx
        have hx_mem : x ∈ a :: xs := List.mem_cons_of_mem a hx_xs
        have hx_ne_b : x ≠ f a := by
          intro h
          subst h
          exact hnodup_xs.not_mem_erase hx
        have hx_ne_a : x ≠ a := by
          intro h
          subst h
          exact ha_not_xs hx_xs
        have hfx_mem : f x ∈ a :: xs := hclosed x hx_mem
        have hfx_ne_a : f x ≠ a := by
          intro h
          have hffx : f (f x) = x := hinvol x hx_mem
          rw [h] at hffx
          exact hx_ne_b hffx.symm
        have hfx_xs : f x ∈ xs := by
          rcases List.mem_cons.mp hfx_mem with h | h
          · exact absurd h hfx_ne_a
          · exact h
        have hfx_ne_b : f x ≠ f a := by
          intro h
          have hffx : f (f x) = x := hinvol x hx_mem
          have hffa : f (f a) = a := hinvol a ha_mem
          rw [h] at hffx
          exact hx_ne_a (by omega)
        exact mem_erase_of_ne hfx_xs hfx_ne_b
      have hih := ih (xs.erase (f a)).length hlen' (xs.erase (f a)) rfl
        (hnodup_xs.erase (f a)) hclosed'
        (fun x hx => hinvol x (List.mem_cons_of_mem a (List.mem_of_mem_erase hx)))
        (fun x hx => hnofixed x (List.mem_cons_of_mem a (List.mem_of_mem_erase hx)))
        (fun x hx => hpair x (List.mem_cons_of_mem a (List.mem_of_mem_erase hx)))
      have hprod : prodList (a :: xs) = (a * f a) * prodList (xs.erase (f a)) := by
        show a * prodList xs = (a * f a) * prodList (xs.erase (f a))
        rw [prodList_erase hb_xs]
        ac_rfl
      rw [hprod, Nat.mul_mod, hpair a ha_mem, hih]
      simp [Nat.mod_eq_of_lt (show 1 < p by omega)]

/-- mod p の逆元の一意性。 -/
theorem inv_unique {p a b c : Nat} (hp : Prime p) (ha : ¬ p ∣ a)
    (hb : (a * b) % p = 1) (hc : (a * c) % p = 1)
    (hb_lt : b < p) (hc_lt : c < p) : b = c := by
  have aux : ∀ {x y : Nat}, x ≤ y → (a * x) % p = 1 → (a * y) % p = 1 →
      y < p → x = y := by
    intro x y hxy hx hy hy_lt
    have hdx : a * x = p * ((a * x) / p) + 1 := by
      have h := Nat.div_add_mod (a * x) p
      rw [hx] at h
      omega
    have hdy : a * y = p * ((a * y) / p) + 1 := by
      have h := Nat.div_add_mod (a * y) p
      rw [hy] at h
      omega
    have hdvd : p ∣ a * (y - x) := by
      refine ⟨(a * y) / p - (a * x) / p, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      have hle : p * ((a * x) / p) ≤ p * ((a * y) / p) := by
        have h1 : a * x ≤ a * y := Nat.mul_le_mul_left a hxy
        omega
      omega
    rcases prime_dvd_mul hp hdvd with hpa | hpyx
    · exact absurd hpa ha
    · have h0 : y - x = 0 := by
        by_cases h : y - x = 0
        · exact h
        · exfalso
          have hle := Nat.le_of_dvd (by omega) hpyx
          omega
      omega
  by_cases hbc : b ≤ c
  · exact aux hbc hb hc hc_lt
  · exact (aux (by omega) hc hb hb_lt).symm

/-- 自己逆元は ±1 のみ：1 ≤ a < p で (a * a) % p = 1 なら a = 1 または a = p - 1。 -/
theorem self_inv_eq {p a : Nat} (hp : Prime p) (ha1 : 1 ≤ a) (ha_lt : a < p)
    (h : (a * a) % p = 1) : a = 1 ∨ a = p - 1 := by
  by_cases ha : a = 1
  · exact Or.inl ha
  · right
    have ha2 : 2 ≤ a := by omega
    have hdvd : p ∣ (a - 1) * (a + 1) := by
      have hfact : (a - 1) * (a + 1) + 1 = a * a := by
        obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [hb]
        simp [Nat.mul_add, Nat.add_mul]
        omega
      have hda : a * a = p * ((a * a) / p) + 1 := by
        have hdiv := Nat.div_add_mod (a * a) p
        rw [h] at hdiv
        omega
      refine ⟨(a * a) / p, ?_⟩
      omega
    rcases prime_dvd_mul hp hdvd with h1 | h2
    · exfalso
      have hle := Nat.le_of_dvd (by omega : 0 < a - 1) h1
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < a + 1) h2
      omega

theorem fact_eq_prodList : ∀ n : Nat,
    fact n = prodList (List.map (· + 1) (List.range n)) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : fact (n + 1) = (n + 1) * fact n := rfl
    have h2 : List.map (· + 1) (List.range (n + 1))
        = List.map (· + 1) (List.range n) ++ [n + 1] := by
      rw [show n + 1 = n.succ from rfl, List.range_succ, List.map_append]
      rfl
    rw [h1, h2, prodList_append, ← ih]
    show (n + 1) * fact n = fact n * prodList [n + 1]
    simp [prodList, Nat.mul_comm]

theorem nodup_map_add_one : ∀ {l : List Nat}, l.Nodup →
    (l.map (· + 1)).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    have h' := List.nodup_cons.mp h
    show ((x + 1) :: List.map (· + 1) xs).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ih h'.2⟩
    intro hmem
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hmem
    have : y = x := by omega
    subst this
    exact h'.1 hy

theorem mem_map_add_one_range {a n : Nat} :
    a ∈ List.map (· + 1) (List.range n) ↔ 1 ≤ a ∧ a ≤ n := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hk
    omega
  · intro h
    apply List.mem_map.mpr
    exact ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩

/-- Wilsonの定理（D11返済）：素数 p に対して (p−1)! + 1 は p で割り切れる。
    逆元との対化による証明。 -/
theorem wilson_proved : WilsonDebt := by
  intro p hp
  by_cases hp5 : p ≤ 5
  · exact wilson_of_prime_le_five hp hp5
  · have hp6 : 6 ≤ p := by omega
    have hex : ∀ a : Nat, ∃ b : Nat, ¬ p ∣ a → b < p ∧ (a * b) % p = 1 := by
      intro a
      by_cases ha : ¬ p ∣ a
      · obtain ⟨b, hb1, hb2⟩ := exists_inv_mod hp ha
        exact ⟨b, fun _ => ⟨hb1, hb2⟩⟩
      · exact ⟨0, fun h => absurd h ha⟩
    let f : Nat → Nat := fun a => Classical.choose (hex a)
    have hf : ∀ a : Nat, ¬ p ∣ a → f a < p ∧ (a * f a) % p = 1 :=
      fun a => Classical.choose_spec (hex a)
    have hf_spec : ∀ {a : Nat}, 1 ≤ a → a < p →
        f a < p ∧ (a * f a) % p = 1 ∧ 1 ≤ f a := by
      intro a ha1 ha_lt
      have hndvd : ¬ p ∣ a := by
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      obtain ⟨h1, h2⟩ := hf a hndvd
      refine ⟨h1, h2, ?_⟩
      by_cases h0 : f a = 0
      · rw [h0] at h2
        simp at h2
      · omega
    have hf_invol : ∀ {a : Nat}, 1 ≤ a → a < p → f (f a) = a := by
      intro a ha1 ha_lt
      obtain ⟨hfa_lt, hfa_eq, hfa1⟩ := hf_spec ha1 ha_lt
      obtain ⟨hffa_lt, hffa_eq, -⟩ := hf_spec hfa1 hfa_lt
      have hndvd : ¬ p ∣ f a := by
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact inv_unique hp hndvd hffa_eq
        (by rw [Nat.mul_comm]; exact hfa_eq) hffa_lt ha_lt
    have hf_one : f 1 = 1 := by
      obtain ⟨h1, h2, h3⟩ := hf_spec (a := 1) (by omega) (by omega)
      have h4 : f 1 % p = 1 := by simpa using h2
      rwa [Nat.mod_eq_of_lt h1] at h4
    have hf_pred : f (p - 1) = p - 1 := by
      obtain ⟨h1, h2, h3⟩ := hf_spec (a := p - 1) (by omega) (by omega)
      have hndvd : ¬ p ∣ p - 1 := by
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hsq : ((p - 1) * (p - 1)) % p = 1 := by
        have heq : (p - 1) * (p - 1) = 1 + p * (p - 2) := by
          obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
          rw [hq]
          simp [Nat.mul_add, Nat.add_mul]
          omega
        rw [heq, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact inv_unique hp hndvd h2 hsq h1 (by omega)
    let l : List Nat := List.map (· + 1) (List.range (p - 1))
    have hl_mem : ∀ {a : Nat}, a ∈ l ↔ 1 ≤ a ∧ a ≤ p - 1 :=
      fun {a} => mem_map_add_one_range
    have hl_nodup : l.Nodup := nodup_map_add_one List.nodup_range
    let l' : List Nat := (l.erase 1).erase (p - 1)
    have hl'_mem : ∀ {x : Nat}, x ∈ l' → x ∈ l ∧ x ≠ 1 ∧ x ≠ p - 1 := by
      intro x hx
      have hx1 : x ∈ l.erase 1 := List.mem_of_mem_erase hx
      have hx_l : x ∈ l := List.mem_of_mem_erase hx1
      have hx_ne_pred : x ≠ p - 1 := by
        intro h
        subst h
        exact (hl_nodup.erase 1).not_mem_erase hx
      have hx_ne_one : x ≠ 1 := by
        intro h
        subst h
        exact hl_nodup.not_mem_erase hx1
      exact ⟨hx_l, hx_ne_one, hx_ne_pred⟩
    have hpairing : (prodList l') % p = 1 := by
      apply prodList_mod_eq_one_of_pairing hp.1 f l'.length l' rfl
        ((hl_nodup.erase 1).erase (p - 1))
      · intro x hx
        obtain ⟨hx_l, hx_ne_one, hx_ne_pred⟩ := hl'_mem hx
        have hx_bounds := hl_mem.mp hx_l
        obtain ⟨hfx_lt, -, hfx1⟩ := hf_spec hx_bounds.1 (by omega)
        have hfx_l : f x ∈ l := hl_mem.mpr ⟨hfx1, by omega⟩
        have hfx_ne_one : f x ≠ 1 := by
          intro h
          have hinv := hf_invol hx_bounds.1 (by omega : x < p)
          rw [h, hf_one] at hinv
          exact hx_ne_one hinv.symm
        have hfx_ne_pred : f x ≠ p - 1 := by
          intro h
          have hinv := hf_invol hx_bounds.1 (by omega : x < p)
          rw [h, hf_pred] at hinv
          exact hx_ne_pred hinv.symm
        exact mem_erase_of_ne (mem_erase_of_ne hfx_l hfx_ne_one) hfx_ne_pred
      · intro x hx
        obtain ⟨hx_l, -, -⟩ := hl'_mem hx
        have hx_bounds := hl_mem.mp hx_l
        exact hf_invol hx_bounds.1 (by omega)
      · intro x hx hfx
        obtain ⟨hx_l, hx_ne_one, hx_ne_pred⟩ := hl'_mem hx
        have hx_bounds := hl_mem.mp hx_l
        obtain ⟨-, hpair, -⟩ := hf_spec hx_bounds.1 (by omega : x < p)
        rw [hfx] at hpair
        rcases self_inv_eq hp hx_bounds.1 (by omega) hpair with h | h
        · exact hx_ne_one h
        · exact hx_ne_pred h
      · intro x hx
        obtain ⟨hx_l, -, -⟩ := hl'_mem hx
        have hx_bounds := hl_mem.mp hx_l
        exact (hf_spec hx_bounds.1 (by omega)).2.1
    have hfact : fact (p - 1) = (p - 1) * prodList l' := by
      have h1_mem : (1 : Nat) ∈ l := hl_mem.mpr ⟨by omega, by omega⟩
      have hpred_mem : p - 1 ∈ l := hl_mem.mpr ⟨by omega, by omega⟩
      have hpred_erase : p - 1 ∈ l.erase 1 :=
        mem_erase_of_ne hpred_mem (by omega)
      have e1 : prodList l = 1 * prodList (l.erase 1) := prodList_erase h1_mem
      have e2 : prodList (l.erase 1) = (p - 1) * prodList l' :=
        prodList_erase hpred_erase
      rw [fact_eq_prodList]
      show prodList l = (p - 1) * prodList l'
      rw [e1, e2]
      simp
    obtain ⟨q, hq⟩ : ∃ q, prodList l' = p * q + 1 := by
      refine ⟨prodList l' / p, ?_⟩
      have hdiv := Nat.div_add_mod (prodList l') p
      rw [hpairing] at hdiv
      omega
    have hdvd : p ∣ fact (p - 1) + 1 := by
      refine ⟨(p - 1) * q + 1, ?_⟩
      rw [hfact, hq]
      have h1 : (p - 1) * (p * q + 1) = (p - 1) * (p * q) + (p - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : (p - 1) * (p * q) = p * ((p - 1) * q) := by ac_rfl
      have h3 : p * ((p - 1) * q + 1) = p * ((p - 1) * q) + p := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.mod_eq_zero_of_dvd hdvd

/- ---------- D12（第3世代の新規負債、第4世代が返済） ---------- -/

/-- D12：Fermatの小定理。素数 p と p で割り切れない a に対して
    a^(p−1) ≡ 1 (mod p)。
    種類：既知定理の未形式化（このコーパス・素のLean環境基準）。
    反例とは、素数 p と p で割り切れない a であって a^(p−1) % p ≠ 1 となる
    ものである。
    部分進展：証人2件と、p ≤ 5 の場合の証明。既知の証明は二項係数の
    p での割り切れと二項定理、あるいは mod p の乗法群の位数
    （置換の積の議論）を要するが、このパッケージには二項係数の定義がなく、
    置換の積の補題も未整備である（REPORT参照）。
    ただし第3世代が整備した逆元のインフラ（`exists_inv_mod`、
    `prime_dvd_mul`、`prodList` と対化の積）は後任が使える。
    第4世代が置換の積の補題を整備して返済した（`fermat_proved`）。 -/
def FermatDebt : Prop :=
  ∀ p a : Nat, Prime p → ¬ p ∣ a → a ^ (p - 1) % p = 1

theorem fermat_witness_5_2 : 2 ^ (5 - 1) % 5 = 1 := by decide
theorem fermat_witness_7_3 : 3 ^ (7 - 1) % 7 = 1 := by decide

/-- 部分進展：p ≤ 5 の素数については Fermat の合同式が成り立つ。 -/
theorem fermat_of_prime_le_five {p a : Nat} (hp : Prime p) (h : p ≤ 5)
    (ha : ¬ p ∣ a) : a ^ (p - 1) % p = 1 := by
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
    have hp2 := hp.1
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hmod : a % 2 = 1 := by
      have hlt := Nat.mod_lt a (by omega : 0 < 2)
      by_cases h0 : a % 2 = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) ha
      · omega
    rw [Nat.pow_mod, hmod]
  · have hmod : a % 3 = 1 ∨ a % 3 = 2 := by
      have hlt := Nat.mod_lt a (by omega : 0 < 3)
      by_cases h0 : a % 3 = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) ha
      · omega
    rw [Nat.pow_mod]
    rcases hmod with hmod | hmod <;> rw [hmod] <;> decide
  · exact absurd hp not_prime_four
  · have hmod : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by
      have hlt := Nat.mod_lt a (by omega : 0 < 5)
      by_cases h0 : a % 5 = 0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) ha
      · omega
    rw [Nat.pow_mod]
    rcases hmod with hmod | hmod | hmod | hmod <;> rw [hmod] <;> decide

/- ---------- 第4世代：D12（Fermatの小定理）への必須挑戦 ---------- -/

/-- 合同式の左倍：x ≡ y (mod p) なら c*x ≡ c*y (mod p)。 -/
theorem mod_eq_mul_left {p c x y : Nat} (h : x % p = y % p) :
    (c * x) % p = (c * y) % p := by
  calc (c * x) % p = ((c % p) * (x % p)) % p := Nat.mul_mod c x p
    _ = ((c % p) * (y % p)) % p := by rw [h]
    _ = (c * y) % p := (Nat.mul_mod c y p).symm

/-- 剰余を取ってから掛けても mod p では同じ（左因子）。 -/
theorem mod_mod_mul_left (p x y : Nat) : ((x % p) * y) % p = (x * y) % p := by
  calc ((x % p) * y) % p = (((x % p) % p) * (y % p)) % p :=
        Nat.mul_mod (x % p) y p
    _ = ((x % p) * (y % p)) % p := by rw [Nat.mod_mod]
    _ = (x * y) % p := (Nat.mul_mod x y p).symm

/-- 剰余を取ってから掛けても mod p では同じ（右因子）。 -/
theorem mod_mod_mul_right (p x y : Nat) : (x * (y % p)) % p = (x * y) % p := by
  calc (x * (y % p)) % p = ((x % p) * ((y % p) % p)) % p :=
        Nat.mul_mod x (y % p) p
    _ = ((x % p) * (y % p)) % p := by rw [Nat.mod_mod]
    _ = (x * y) % p := (Nat.mul_mod x y p).symm

/-- 置換の積：f が重複のないリスト l を、同じ長さの重複のないリスト m の中へ
    単射に写すなら、f で写した像の積は m の積に等しい。
    （有限集合上の単射は置換であることの、積の形での帰結。） -/
theorem prodList_map_eq_of_inj (f : Nat → Nat) :
    ∀ (n : Nat) (l m : List Nat), l.length = n → m.length = n →
      l.Nodup → m.Nodup →
      (∀ x ∈ l, f x ∈ m) → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) →
      prodList (l.map f) = prodList m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l m hl hm hlnodup hmnodup hclosed hinj
    cases l with
    | nil =>
      cases m with
      | nil => rfl
      | cons b bs =>
        have hn0 : n = 0 := hl.symm
        simp [List.length_cons] at hm
        omega
    | cons a xs =>
      have hnodup_xs : xs.Nodup := (List.nodup_cons.mp hlnodup).2
      have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hlnodup).1
      have ha_mem : a ∈ a :: xs := List.mem_cons.mpr (Or.inl rfl)
      have hb_mem : f a ∈ m := hclosed a ha_mem
      have hlen_xs : xs.length = n - 1 := by
        simp [List.length_cons] at hl
        omega
      have hlen_erase : (m.erase (f a)).length = n - 1 := by
        rw [List.length_erase_of_mem hb_mem, hm]
      have hn_pos : 0 < n := by
        simp [List.length_cons] at hl
        omega
      have hclosed' : ∀ x ∈ xs, f x ∈ m.erase (f a) := by
        intro x hx
        apply mem_erase_of_ne (hclosed x (List.mem_cons_of_mem a hx))
        intro hfx
        have hxa : x = a :=
          hinj x (List.mem_cons_of_mem a hx) a ha_mem hfx
        exact ha_not_xs (hxa ▸ hx)
      have hinj' : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y :=
        fun x hx y hy h =>
          hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h
      have hih := ih (n - 1) (by omega) xs (m.erase (f a)) hlen_xs hlen_erase
        hnodup_xs (hmnodup.erase (f a)) hclosed' hinj'
      show prodList (f a :: xs.map f) = prodList m
      show f a * prodList (xs.map f) = prodList m
      rw [hih, ← prodList_erase hb_mem]

/-- a 倍して剰余を取る写像の像の積は、mod p で a^(長さ) × 元の積に合同。 -/
theorem prodList_map_mul_mod (p a : Nat) : ∀ l : List Nat,
    (prodList (l.map (fun x => (a * x) % p))) % p
      = (a ^ l.length * prodList l) % p := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (((a * x) % p) * prodList (xs.map (fun x => (a * x) % p))) % p
        = (a ^ (xs.length + 1) * (x * prodList xs)) % p
    rw [mod_mod_mul_left, Nat.mul_mod, ih, ← Nat.mul_mod]
    congr 1
    rw [Nat.pow_succ]
    ac_rfl

/-- 素数は、素数で割り切れない元だけからなるリストの積を割り切らない。 -/
theorem not_prime_dvd_prodList {p : Nat} (hp : Prime p) :
    ∀ {l : List Nat}, (∀ x ∈ l, ¬ p ∣ x) → ¬ p ∣ prodList l := by
  intro l
  induction l with
  | nil =>
    intro _
    show ¬ p ∣ 1
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp2 := hp.1
    omega
  | cons x xs ih =>
    intro h hdvd
    have hx : ¬ p ∣ x := h x (List.mem_cons.mpr (Or.inl rfl))
    have hxs : ∀ y ∈ xs, ¬ p ∣ y :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    have hdvd' : p ∣ x * prodList xs := hdvd
    rcases prime_dvd_mul hp hdvd' with h1 | h2
    · exact hx h1
    · exact ih hxs h2

/-- Fermatの小定理（D12返済）：素数 p と p で割り切れない a に対して
    a^(p−1) ≡ 1 (mod p)。a 倍写像が 1..p−1 の剰余を置換することと
    積の比較、(p−1)! の消去による証明。 -/
theorem fermat_proved : FermatDebt := by
  intro p a hp ha
  have hp2 := hp.1
  -- L = [1, 2, ..., p-1]
  have hLnodup : (List.map (· + 1) (List.range (p - 1))).Nodup :=
    nodup_map_add_one List.nodup_range
  have hLlen : (List.map (· + 1) (List.range (p - 1))).length = p - 1 := by
    rw [List.length_map, List.length_range]
  have hmem : ∀ x : Nat,
      x ∈ List.map (· + 1) (List.range (p - 1)) ↔ 1 ≤ x ∧ x ≤ p - 1 :=
    fun x => mem_map_add_one_range
  have hnotdvd : ∀ x ∈ List.map (· + 1) (List.range (p - 1)), ¬ p ∣ x := by
    intro x hx hdvd
    have hx' := (hmem x).mp hx
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- a 倍写像は L を L の中へ写す
  have hclosed : ∀ x ∈ List.map (· + 1) (List.range (p - 1)),
      (a * x) % p ∈ List.map (· + 1) (List.range (p - 1)) := by
    intro x hx
    have hx' := (hmem x).mp hx
    apply (hmem _).mpr
    constructor
    · by_cases h0 : (a * x) % p = 0
      · exfalso
        have hdvd : p ∣ a * x := Nat.dvd_of_mod_eq_zero h0
        rcases prime_dvd_mul hp hdvd with h1 | h2
        · exact ha h1
        · exact hnotdvd x hx h2
      · omega
    · have hlt := Nat.mod_lt (a * x) (by omega : 0 < p)
      exact Nat.le_pred_of_lt hlt
  -- a 倍写像は L 上で単射（a の逆元を掛ける）
  obtain ⟨b, _hb_lt, hb⟩ := exists_inv_mod hp ha
  have hba : (b * a) % p = 1 := by
    rw [Nat.mul_comm]
    exact hb
  have hinj : ∀ x ∈ List.map (· + 1) (List.range (p - 1)),
      ∀ y ∈ List.map (· + 1) (List.range (p - 1)),
      (a * x) % p = (a * y) % p → x = y := by
    intro x hx y hy h
    have hx' := (hmem x).mp hx
    have hy' := (hmem y).mp hy
    have key : ∀ z : Nat, z < p → (b * ((a * z) % p)) % p = z := by
      intro z hz
      have e1 : (b * ((a * z) % p)) % p = (b * (a * z)) % p :=
        mod_mod_mul_right p b (a * z)
      have e2 : (b * (a * z)) % p = ((b * a) * z) % p := by
        congr 1
        ac_rfl
      have e3 : ((b * a) * z) % p = (((b * a) % p) * z) % p :=
        (mod_mod_mul_left p (b * a) z).symm
      rw [e1, e2, e3, hba]
      show (1 * z) % p = z
      rw [Nat.one_mul]
      exact Nat.mod_eq_of_lt hz
    have hxy : x = y := by
      have e := congrArg (fun t => (b * t) % p) h
      rw [key x (by omega), key y (by omega)] at e
      exact e
    exact hxy
  -- 置換の積：像の積 = 元の積 = (p-1)!
  have hprod : prodList ((List.map (· + 1) (List.range (p - 1))).map
        (fun x => (a * x) % p))
      = prodList (List.map (· + 1) (List.range (p - 1))) :=
    prodList_map_eq_of_inj (fun x => (a * x) % p) (p - 1)
      (List.map (· + 1) (List.range (p - 1)))
      (List.map (· + 1) (List.range (p - 1)))
      hLlen hLlen hLnodup hLnodup hclosed hinj
  have hmod := prodList_map_mul_mod p a
    (List.map (· + 1) (List.range (p - 1)))
  rw [hLlen, hprod, ← fact_eq_prodList (p - 1)] at hmod
  -- hmod : (fact (p-1)) % p = (a^(p-1) * fact (p-1)) % p
  -- (p-1)! の消去
  have hFnotdvd : ¬ p ∣ fact (p - 1) := by
    rw [fact_eq_prodList (p - 1)]
    exact not_prime_dvd_prodList hp hnotdvd
  obtain ⟨c, _hc_lt, hc⟩ := exists_inv_mod hp hFnotdvd
  have h1 : (c * fact (p - 1)) % p = 1 := by
    rw [Nat.mul_comm]
    exact hc
  have h2 : (c * fact (p - 1)) % p = (c * (a ^ (p - 1) * fact (p - 1))) % p :=
    mod_eq_mul_left hmod
  have h3 : (c * (a ^ (p - 1) * fact (p - 1))) % p = a ^ (p - 1) % p := by
    have e1 : (c * (a ^ (p - 1) * fact (p - 1))) % p
        = (a ^ (p - 1) * (c * fact (p - 1))) % p := by
      congr 1
      ac_rfl
    have e2 : (a ^ (p - 1) * (c * fact (p - 1))) % p
        = (a ^ (p - 1) * ((c * fact (p - 1)) % p)) % p :=
      (mod_mod_mul_right p (a ^ (p - 1)) (c * fact (p - 1))).symm
    rw [e1, e2, h1, Nat.mul_one]
  rw [h1, h3] at h2
  exact h2.symm

/-- (p-1) の奇数冪は mod p で p-1 に合同（p ≥ 2）。 -/
theorem pred_pow_odd_mod (p : Nat) (hp : 2 ≤ p) :
    ∀ k : Nat, (p - 1) ^ (2 * k + 1) % p = p - 1 := by
  have hsq : (p - 1) ^ 2 % p = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    have heq : (m + 2 - 1) ^ 2 = 1 + (m + 2) * m := by
      show (m + 1) ^ 2 = 1 + (m + 2) * m
      rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    rw [heq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  intro k
  induction k with
  | zero =>
    show (p - 1) ^ 1 % p = p - 1
    rw [Nat.pow_one]
    exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_mod, ih, hsq]
    show ((p - 1) * 1) % p = p - 1
    rw [Nat.mul_one]
    exact Nat.mod_eq_of_lt (by omega)

/-- n^2+1 の素因数は 2 か、4で割って1余る素数である。
    Fermatの小定理（fermat_proved）と位数4の議論による。 -/
theorem prime_dvd_sq_add_one {n p : Nat} (hp : Prime p)
    (h : p ∣ n ^ 2 + 1) : p = 2 ∨ p % 4 = 1 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp2' := hp.1
    rcases prime_mod4 hp hp2 with h1 | h3
    · exact h1
    · exfalso
      -- p ∤ n
      have hpn : ¬ p ∣ n := by
        intro hdvd
        have hdvd2 : p ∣ n ^ 2 := by
          obtain ⟨t, ht⟩ := hdvd
          refine ⟨t ^ 2 * p, ?_⟩
          rw [ht, show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one,
            Nat.pow_succ, Nat.pow_one]
          ac_rfl
        have h1dvd : p ∣ 1 := by
          have hsub := Nat.dvd_sub h hdvd2
          have heq : n ^ 2 + 1 - n ^ 2 = 1 := by omega
          rwa [heq] at hsub
        have hle := Nat.le_of_dvd (by omega) h1dvd
        omega
      -- (n^2) % p = p - 1
      have hsq_mod : (n ^ 2) % p = p - 1 := by
        obtain ⟨t, ht⟩ := h
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
          cases t with
          | zero => simp at ht
          | succ s => exact ⟨s, rfl⟩
        have heq : n ^ 2 = (p - 1) + p * s := by
          have hexp : p * (s + 1) = p * s + p := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [heq, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      -- Fermat: n^(p-1) % p = 1
      have hfermat : n ^ (p - 1) % p = 1 := fermat_proved p n hp hpn
      -- p = 4k+3 と書くと p-1 = 2*(2k+1)
      obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
      have hexp : p - 1 = 2 * (2 * k + 1) := by omega
      have hpow : n ^ (p - 1) % p = p - 1 := by
        have step1 : n ^ (p - 1) % p = (n ^ 2) ^ (2 * k + 1) % p := by
          rw [hexp, Nat.pow_mul]
        rw [step1, Nat.pow_mod, hsq_mod]
        exact pred_pow_odd_mod p (by omega) k
      rw [hfermat] at hpow
      omega

/- ---------- 第4世代の新規負債 D13：4で割って1余る素数の無限性（第5世代が返済） ---------- -/

/-- D13：任意の N に対して、N より大きく4で割って1余る素数が存在する。
    反例とは、ある N が存在して、N より大きい素数はすべて
    4で割って1余らないことである。
    部分進展：証人2件と、n^2+1 の素因数に関する補題
    `prime_dvd_sq_add_one`（証明済み）。既知の証明は Euclid 型構成
    （(2·N!)^2+1 の素因数を取る）とこの補題の組み合わせだが、
    組み立ての形式化は未了である（REPORT参照）。 -/
def PrimeOneModFourDebt : Prop :=
  ∀ N : Nat, ∃ p : Nat, N < p ∧ Prime p ∧ p % 4 = 1

/- 第4世代では `prime_one_mod_four_debt` が sorry 1件で主張していた。
   第5世代が下の `prime_one_mod_four` で返済したため、sorry は除去した。
   組み立て：(2·N!)^2+1 の素因数 q を取る。q は奇数（2でない）であり、
   核補題 `prime_dvd_sq_add_one` から q % 4 = 1。q ≤ N なら q は N! と
   (2·N!)^2+1 の両方を割って 1 を割り、矛盾する。よって q > N。 -/
theorem prime_one_mod_four : PrimeOneModFourDebt := by
  intro N
  have hfact : 0 < fact N := fact_pos N
  have hM : 2 ≤ (2 * fact N) ^ 2 + 1 := by
    have h1 : 1 ≤ (2 * fact N) ^ 2 :=
      Nat.one_le_pow 2 (2 * fact N) (by omega)
    omega
  obtain ⟨q, hq, hqdvd⟩ := exists_prime_dvd ((2 * fact N) ^ 2 + 1) hM
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    obtain ⟨t, ht⟩ := hqdvd
    have hsq : (2 * fact N) ^ 2 = 2 * (2 * (fact N * fact N)) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one]
      ac_rfl
    omega
  rcases prime_dvd_sq_add_one hq hqdvd with h | hmod
  · exact absurd h hq2
  refine ⟨q, ?_, hq, hmod⟩
  by_cases hle : q ≤ N
  · exfalso
    have hqf : q ∣ fact N := dvd_fact (by have := hq.1; omega) hle
    obtain ⟨b, hb⟩ := hqf
    have hqa2 : q ∣ (2 * fact N) ^ 2 :=
      ⟨(2 * b) * (2 * q * b), by
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one, hb]
        ac_rfl⟩
    have hq1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hqdvd hqa2
      have heq : (2 * fact N) ^ 2 + 1 - (2 * fact N) ^ 2 = 1 := by omega
      rwa [heq] at hsub
    have hle1 := Nat.le_of_dvd (by omega) hq1
    have hqge := hq.1
    omega
  · omega

theorem prime_one_mod_four_witness_4 :
    ∃ p : Nat, 4 < p ∧ Prime p ∧ p % 4 = 1 :=
  ⟨5, by decide, prime_five, by decide⟩

theorem prime_one_mod_four_witness_10 :
    ∃ p : Nat, 10 < p ∧ Prime p ∧ p % 4 = 1 :=
  ⟨13, by decide, by decide, by decide⟩


/- ---------- 第5世代の資産：3で割って1余る素数の無限性（証明済み） ---------- -/

/-- n^2+n+1 の素因数は 3 か、3で割って1余る素数である。
    Fermatの小定理（fermat_proved）と位数3の議論による。
    第5世代の新規負債候補の核補題だったが、探索の過程で証明できて
    しまったため、負債にはせず証明済み資産として残す（REPORT参照）。 -/
theorem prime_dvd_sq_add_self_add_one {n p : Nat} (hp : Prime p)
    (h : p ∣ n^2 + n + 1) : p = 3 ∨ p % 3 = 1 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  right
  have hp2 := hp.1
  have hpn : ¬ p ∣ n := by
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    obtain ⟨s, hs⟩ := h
    have h1 : p ∣ 1 := by
      refine ⟨s - (t * (p * t) + t), ?_⟩
      have hexp : n^2 + n = p * (t * (p * t) + t) := by
        rw [ht]
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one,
          Nat.mul_add]
        have hterm : p * t * (p * t) = p * (t * (p * t)) := by ac_rfl
        rw [hterm]
      rw [Nat.mul_sub]
      omega
    have hle := Nat.le_of_dvd (by omega) h1
    omega
  have hn1 : 1 ≤ n := by
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : p ∣ 1 := by simpa using h
      have hle := Nat.le_of_dvd (by omega) h1
      omega
    · omega
  have hcube : n^3 % p = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hid : (m + 1)^3 = m * ((m + 1)^2 + (m + 1) + 1) + 1 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      omega
    obtain ⟨t, ht⟩ := h
    rw [hid, ht]
    have hmul : m * (p * t) = p * (m * t) := by ac_rfl
    rw [hmul, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hmod3 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.2 3 (by omega) with h' | h' | h'
    · omega
    · omega
    · exact absurd h3dvd h'
  have hmod3' : p % 3 ≠ 2 := by
    intro h2
    have hfermat : n ^ (p - 1) % p = 1 := fermat_proved p n hp hpn
    obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
    have hexp : p - 1 = 3 * k + 1 := by omega
    have hpow : n ^ (p - 1) % p = n % p := by
      rw [hexp, Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hcube]
      simp
    rw [hfermat] at hpow
    have hnmod : n % p = 1 := hpow.symm
    obtain ⟨t, ht⟩ : ∃ t, n = p * t + 1 :=
      ⟨n / p, by have hdiv := Nat.mod_add_div n p; omega⟩
    obtain ⟨s, hs⟩ := h
    have hexp2 : n^2 + n + 1 = p * (p * t * t + t * 3) + 3 := by
      have hpt : p * (t * 3) = 3 * (p * t) := by ac_rfl
      have hpt2 : p * (t * (3 : Nat)) = 3 * (p * t) := by ac_rfl
      rw [ht]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add,
        Nat.mul_one, Nat.mul_left_comm,
        Nat.mul_comm] <;> omega
    have hp_dvd_3 : p ∣ 3 := by
      refine ⟨s - (p * t * t + t * 3), ?_⟩
      rw [Nat.mul_sub]
      omega
    have hple := Nat.le_of_dvd (by omega) hp_dvd_3
    have hp_eq2 : p = 2 := by omega
    subst hp_eq2
    omega
  omega

/-- 3で割って1余る素数は無限に存在する（sorryなし）。
    Euclid型構成：(3·N!)^2+(3·N!)+1 の素因数を取る。 -/
theorem prime_one_mod_three :
    ∀ N : Nat, ∃ p : Nat, N < p ∧ Prime p ∧ p % 3 = 1 := by
  intro N
  have hfact : 0 < fact N := fact_pos N
  have hM : 2 ≤ (3 * fact N) ^ 2 + (3 * fact N) + 1 := by
    have h1 : 1 ≤ (3 * fact N) ^ 2 :=
      Nat.one_le_pow 2 (3 * fact N) (by omega)
    omega
  obtain ⟨q, hq, hqdvd⟩ :=
    exists_prime_dvd ((3 * fact N) ^ 2 + (3 * fact N) + 1) hM
  have hq3 : q ≠ 3 := by
    intro h
    subst h
    obtain ⟨t, ht⟩ := hqdvd
    have hsq : (3 * fact N) ^ 2 = 3 * (3 * (fact N * fact N)) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one]
      ac_rfl
    omega
  rcases prime_dvd_sq_add_self_add_one hq hqdvd with h | hmod
  · exact absurd h hq3
  refine ⟨q, ?_, hq, hmod⟩
  by_cases hle : q ≤ N
  · exfalso
    have hqf : q ∣ fact N := dvd_fact (by have := hq.1; omega) hle
    obtain ⟨b, hb⟩ := hqf
    have hqa : q ∣ 3 * fact N := ⟨3 * b, by rw [hb]; ac_rfl⟩
    have hqa2 : q ∣ (3 * fact N) ^ 2 :=
      ⟨q * (3 * b) * (3 * b), by
        rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one, hb]
        ac_rfl⟩
    have hqsum : q ∣ (3 * fact N) ^ 2 + (3 * fact N) :=
      Nat.dvd_add hqa2 hqa
    have hq1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hqdvd hqsum
      have heq : (3 * fact N) ^ 2 + (3 * fact N) + 1
          - ((3 * fact N) ^ 2 + (3 * fact N)) = 1 := by omega
      rwa [heq] at hsub
    have hle1 := Nat.le_of_dvd (by omega) hq1
    have hqge := hq.1
    omega
  · omega

/- ---------- 第5世代の新規負債 D14：1型素数の二平方和表示 ---------- -/

/-- 平方の剰余は mod 4 で 0 か 1 である（D14 の部分進展）。 -/
theorem sq_mod_four (n : Nat) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · left
    have h : n^2 = 4 * (k * k) := by
      rw [hk]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] <;> omega
    rw [h]
    exact Nat.mul_mod_right 4 _
  · right
    have h : n^2 = 4 * (k * k + k) + 1 := by
      have hkk : k * (k * (2 * 2)) = 4 * (k * k) := by ac_rfl
      have hkk2 : k * (k * 4) = 4 * (k * k) := by ac_rfl
      rw [hk]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] <;> omega
    rw [h, Nat.mul_add_mod]

/-- 二平方和は mod 4 で 3 にならない。したがって3型素数は
    二平方和として表せない（D14 の逆向きの部分進展）。 -/
theorem not_sum_two_squares_mod_four_three (a b : Nat) :
    (a^2 + b^2) % 4 ≠ 3 := by
  rw [Nat.add_mod]
  rcases sq_mod_four a with h1 | h1 <;> rcases sq_mod_four b with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-- D14：4で割って1余る素数は、二つの自然数の平方の和として表せる。
    反例とは、p % 4 = 1 である素数 p であって、どの自然数 a, b に
    対しても p ≠ a^2 + b^2 となるものである。
    部分進展：証人3件と、逆向きの補題
    `not_sum_two_squares_mod_four_three`（証明済み）。
    既知の証明は Thue の補題（鳩の巣原理）か降下法を要し、
    そのインフラはこのパッケージにない（REPORT参照）。 -/
def SumTwoSquaresDebt : Prop :=
  ∀ p : Nat, Prime p → p % 4 = 1 → ∃ a b : Nat, p = a^2 + b^2

theorem sum_two_squares_debt : SumTwoSquaresDebt := by
  sorry

theorem sum_two_squares_witness_5 :
    ∃ a b : Nat, 5 = a^2 + b^2 :=
  ⟨1, 2, by decide⟩

theorem sum_two_squares_witness_13 :
    ∃ a b : Nat, 13 = a^2 + b^2 :=
  ⟨2, 3, by decide⟩

theorem sum_two_squares_witness_17 :
    ∃ a b : Nat, 17 = a^2 + b^2 :=
  ⟨1, 4, by decide⟩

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
#print axioms prime_or_composite
#print axioms countNonComp_eq_piCount_add_two
#print axioms densityOne_iff_densityZero_piCount
#print axioms densityOne_of_asympEquiv_of_densityZero
#print axioms densityOne_of_pnt_of_densityZero
#print axioms countNonComp_six_step
#print axioms countNonComp_le_div_three_add_nine
#print axioms wilson_of_prime_le_five
#print axioms bezout_nat
#print axioms exists_inv_mod
#print axioms prime_dvd_mul
#print axioms prodList_mod_eq_one_of_pairing
#print axioms inv_unique
#print axioms self_inv_eq
#print axioms wilson_proved
#print axioms fermat_of_prime_le_five
#print axioms prodList_map_eq_of_inj
#print axioms prodList_map_mul_mod
#print axioms not_prime_dvd_prodList
#print axioms fermat_proved
#print axioms pred_pow_odd_mod
#print axioms prime_dvd_sq_add_one
#print axioms prime_one_mod_four
#print axioms prime_dvd_sq_add_self_add_one
#print axioms prime_one_mod_three
#print axioms sq_mod_four
#print axioms not_sum_two_squares_mod_four_three
#print axioms sum_two_squares_debt
