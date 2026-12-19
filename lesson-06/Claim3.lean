set_option autoImplicit false

/-- 素数：2以上で、約数が1と自分自身のみ（レッスン2・3と同じ定義）。 -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- 定義の証人：2は素数。 -/
theorem primeNat_two : PrimeNat 2 := by
  refine ⟨by omega, fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := hm
  have : m ≤ 2 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-- 定義の証人：3は素数。 -/
theorem primeNat_three : PrimeNat 3 := by
  refine ⟨by omega, fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := hm
  have : m ≤ 3 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

/-- 主張3（書かれた通り）：反例 n = 5。
    3つの素数の和は最小でも 2+2+2 = 6 であり、5 には届かない。 -/
theorem claim3_refuted :
    ¬ ∀ n : Nat, ∃ p q r : Nat, PrimeNat p ∧ PrimeNat q ∧ PrimeNat r ∧ n = p + q + r := by
  intro h
  obtain ⟨p, q, r, hp, hq, hr, hn⟩ := h 5
  have h1 := hp.1
  have h2 := hq.1
  have h3 := hr.1
  omega

/-- 既知の定理（弱いGoldbach、Helfgott 2013）の実際の範囲：7以上の奇数。
    証明は試みていない。sorry は定理全体を負う負債として登録する。 -/
theorem weak_goldbach_debt :
    ∀ n : Nat, 7 ≤ n → n % 2 = 1 →
      ∃ p q r : Nat, PrimeNat p ∧ PrimeNat q ∧ PrimeNat r ∧ n = p + q + r := by
  sorry

/-- 境界の実例：7 = 2 + 2 + 3（弱いGoldbachの文が空虚でないことの確認）。 -/
theorem weak_goldbach_boundary :
    ∃ p q r : Nat, PrimeNat p ∧ PrimeNat q ∧ PrimeNat r ∧ 7 = p + q + r :=
  ⟨2, 2, 3, primeNat_two, primeNat_two, primeNat_three, rfl⟩

#print axioms claim3_refuted
#print axioms weak_goldbach_debt
#print axioms weak_goldbach_boundary
