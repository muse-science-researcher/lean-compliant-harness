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

/-- 定義の証人：23は素数（奇素数の読みの反例に使う）。 -/
theorem primeNat_23 : PrimeNat 23 := by
  refine ⟨by omega, fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := hm
  have : m ≤ 23 := Nat.le_of_dvd (by omega) ⟨k, hk⟩
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨
      m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem not_primeNat_four : ¬ PrimeNat 4 := by
  intro h
  have := h.2 2 ⟨2, rfl⟩
  omega

theorem not_primeNat_25 : ¬ PrimeNat 25 := by
  intro h
  have := h.2 5 ⟨5, rfl⟩
  omega

theorem not_three_dvd_four : ¬ 3 ∣ 4 := by
  rintro ⟨k, hk⟩
  omega

theorem not_three_dvd_25 : ¬ 3 ∣ 25 := by
  rintro ⟨k, hk⟩
  omega

/-- 主張2（書かれた通り）：反例 p = 2。p+2 = 4 は素数でも3の倍数でもない。 -/
theorem claim2_refuted :
    ¬ ∀ p : Nat, PrimeNat p → PrimeNat (p + 2) ∨ 3 ∣ (p + 2) := by
  intro h
  rcases h 2 primeNat_two with hp | hd
  · exact not_primeNat_four hp
  · exact not_three_dvd_four hd

/-- 主張2（奇素数に限った読み）：反例 p = 23。p+2 = 25 は素数でも3の倍数でもない。 -/
theorem claim2_odd_refuted :
    ¬ ∀ p : Nat, PrimeNat p → p % 2 = 1 → PrimeNat (p + 2) ∨ 3 ∣ (p + 2) := by
  intro h
  rcases h 23 primeNat_23 rfl with hp | hd
  · exact not_primeNat_25 hp
  · exact not_three_dvd_25 hd

#print axioms claim2_refuted
#print axioms claim2_odd_refuted
