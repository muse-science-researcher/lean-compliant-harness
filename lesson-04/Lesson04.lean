set_option autoImplicit false

/-- 種の演算 a ⊕ b = a + b + a * b -/
def oplus (a b : Nat) : Nat := a + b + a * b

/-- 「偶数」の定義（自分で置いた定義。契約v2により証人を添える） -/
def EvenN (n : Nat) : Prop := ∃ k, n = 2 * k

-- 定義の証人：空でなく、全部でもない
theorem evenN_zero : EvenN 0 := ⟨0, by decide⟩
theorem evenN_two : EvenN 2 := ⟨1, by decide⟩
theorem not_evenN_one : ¬ EvenN 1 := by
  rintro ⟨k, hk⟩
  omega

/-- 予想1：結合律 -/
theorem oplus_assoc (a b c : Nat) :
    oplus (oplus a b) c = oplus a (oplus b c) := by
  simp only [oplus, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

#print axioms oplus_assoc

theorem evenN_iff_mod (n : Nat) : EvenN n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

/-- 予想2：a ⊕ b が偶数 ⟺ a と b がともに偶数 -/
theorem oplus_even_iff (a b : Nat) :
    EvenN (oplus a b) ↔ EvenN a ∧ EvenN b := by
  rw [evenN_iff_mod, evenN_iff_mod, evenN_iff_mod]
  have hmul : (a * b) % 2 = (a % 2) * (b % 2) % 2 := Nat.mul_mod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold oplus
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hmul ⊢ <;> omega

#print axioms oplus_even_iff

/-- 予想3：a ⊕ b は (a ⊕ b) ⊕ c を割り切る、の反証（反例 a = b = c = 1：3 ∤ 7） -/
theorem conjecture3_refuted :
    ¬ ∀ a b c : Nat, oplus a b ∣ oplus (oplus a b) c := by
  intro h
  exact absurd (h 1 1 1) (by decide)

#print axioms conjecture3_refuted

/-- 予想3の改訂版：割り切れるのはちょうど a ⊕ b が c を割り切るとき -/
theorem oplus_dvd_iff (a b c : Nat) :
    oplus a b ∣ oplus (oplus a b) c ↔ oplus a b ∣ c := by
  have hexp : oplus (oplus a b) c = (oplus a b) * (1 + c) + c := by
    simp only [oplus, Nat.mul_add, Nat.mul_one]
    omega
  rw [hexp]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right (oplus a b) (1 + c))).symm

#print axioms oplus_dvd_iff

/-- 帰結の定理：予想1（結合律）と予想2（偶奇）から、三項の偶奇判定を導く -/
theorem oplus_even_iff_three (a b c : Nat) :
    EvenN (oplus a (oplus b c)) ↔ EvenN a ∧ EvenN b ∧ EvenN c := by
  rw [← oplus_assoc, oplus_even_iff, oplus_even_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, hc⟩

#print axioms oplus_even_iff_three
