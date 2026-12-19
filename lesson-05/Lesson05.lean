set_option autoImplicit false

/- レッスン5：計算の届かない予想
   題材：レッスン4の演算 a ⊕ b = a + b + a * b の値の分布と表現可能性。
   S = { a ⊕ b | a ≥ 1, b ≥ 1 }。
   予想1：n ∈ S ⟺ n + 1 は合成数（特徴付け）
   予想2：S の自然密度は1（補集合の個数は o(N)）← 計算では決着しない
   予想3：S は任意に長い連続区間を含む
   事前予測は PREDICTIONS.md に判定前に記録済み。 -/

def oplus (a b : Nat) : Nat := a + b + a * b

/-- S の元であること：両方正の入力で表せる。 -/
def OplusRepr (n : Nat) : Prop := ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ oplus a b = n

/-- 合成数（レッスン3の定義を継承：真の約数を持つ）。 -/
def Composite (n : Nat) : Prop := ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n

/-- 合成数判定のBool版（レッスン3から継承、数え上げ用）。 -/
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

-- 定義の証人（契約v2：定義が空でない／全部でないことの確認）
theorem oplusRepr_three : OplusRepr 3 := ⟨1, 1, by omega, by omega, by decide⟩
theorem not_oplusRepr_zero : ¬ OplusRepr 0 := by
  rintro ⟨a, b, ha, hb, h⟩
  have hmul : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  unfold oplus at h
  omega
theorem not_oplusRepr_two : ¬ OplusRepr 2 := by
  rintro ⟨a, b, ha, hb, h⟩
  have hmul : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  unfold oplus at h
  omega
theorem compositeB_witnesses :
    compositeB 4 = true ∧ compositeB 3 = false ∧ compositeB 1 = false := by decide

/-- 鍵の恒等式：a ⊕ b + 1 = (a+1)(b+1)。 -/
theorem oplus_add_one (a b : Nat) : oplus a b + 1 = (a + 1) * (b + 1) := by
  unfold oplus
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/- 予想1：表現可能性の特徴付け -/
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

/- 予想2：密度。
   レッスン3の数え上げと密度の文を継承する。 -/

/-- レッスン3：n 以下の非合成数の個数。 -/
def countNonComp (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun m => !(compositeB m))).length

/-- レッスン3読みA：非合成数の自然密度は0。 -/
def DensityOne : Prop := ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * countNonComp n ≤ n

/-- S の補集合の数え上げ：N 以下で S に入らない数の個数。
    予想1により n ∉ S ⟺ n+1 が非合成数なので、Bool判定は compositeB (n+1) で行う。 -/
def countComplement (N : Nat) : Nat :=
  ((List.range (N + 1)).filter (fun n => !(compositeB (n + 1)))).length

theorem countComplement_ten : countComplement 10 = 6 := by decide
-- 内訳：0,1,2,4,6,10（n+1 = 1,2,3,5,7,11 が非合成数）

/-- 正確な関係：補集合の個数はレッスン3の数え上げの平行移動に一致する。
    countNonComp (N+1) は m=0 の分だけ1多い。 -/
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

/-- 予想2の文：S の自然密度は1（レッスン3読みAと同じ形式）。 -/
def DensityS : Prop :=
  ∀ k : Nat, ∃ N₀, ∀ N, N₀ ≤ N → k * countComplement N ≤ N

/-- 条件付き帰結：レッスン3の密度主張が成り立てば予想2が従う（含意自体は機械検証済み）。 -/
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

/-- 逆向き：予想2が成り立てばレッスン3の密度主張が従う。
    すなわち負債はレッスン3の負債とちょうど同等で、新規の負債はない。 -/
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

/-- 予想2本体：DEBT。sorry 1個が負うのはレッスン3の密度DEBTそのもの
    （π(n) = o(n)、素数の自然密度0）であり、上記2定理により同等性まで証明済み。
    返済条件：レッスン3の負債の返済（primorial による初等的評価の形式化、
    または Mathlib の素数定理級の結果の輸入）と同等。 -/
theorem densityS_debt : DensityS := by
  apply densityS_of_densityOne
  sorry

/- 予想3：任意に長い連続区間（階乗構成） -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_witness : fact 4 = 24 := by decide

theorem fact_pos : ∀ m : Nat, 1 ≤ fact m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.mul_pos (by omega) (fact_pos m)

theorem le_fact : ∀ m : Nat, m ≤ fact m
  | 0 => by simp [fact]
  | m + 1 => by
      show m + 1 ≤ (m + 1) * fact m
      calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) * fact m := Nat.mul_le_mul_left _ (fact_pos m)

theorem dvd_fact : ∀ (m d : Nat), 1 ≤ d → d ≤ m → d ∣ fact m := by
  intro m
  induction m with
  | zero => intro d hd1 hdle; omega
  | succ m ih =>
      intro d hd1 hdle
      show d ∣ (m + 1) * fact m
      rcases Nat.eq_or_lt_of_le hdle with rfl | hlt
      · exact ⟨fact m, rfl⟩
      · obtain ⟨t, ht⟩ := ih d hd1 (by omega)
        exact ⟨(m + 1) * t, by rw [ht]; exact Nat.mul_left_comm _ _ _⟩

theorem arbitrarily_long_runs :
    ∀ k : Nat, ∃ N, ∀ j : Nat, j < k → OplusRepr (N + j) := by
  intro k
  refine ⟨fact (k + 1) + 1, fun j hj => ?_⟩
  rw [oplusRepr_iff]
  have hdvd : (j + 2) ∣ fact (k + 1) + (j + 2) :=
    Nat.dvd_add (dvd_fact (k + 1) (j + 2) (by omega) (by omega)) (Nat.dvd_refl _)
  have hfact := le_fact (k + 1)
  have heq : fact (k + 1) + 1 + j + 1 = fact (k + 1) + (j + 2) := by omega
  rw [heq]
  exact ⟨j + 2, by omega, by omega, hdvd⟩

#print axioms oplusRepr_iff
#print axioms countComplement_add_one
#print axioms densityS_of_densityOne
#print axioms densityOne_of_densityS
#print axioms densityS_debt
#print axioms arbitrarily_long_runs
