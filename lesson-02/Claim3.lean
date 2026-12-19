set_option autoImplicit false

-- 課題3：「4以上の偶数は、二つの素数の和として表せる」（ゴールドバッハ予想）
--
-- 解釈の選択（明示する。Mathlib なしのため定義はここで与える）:
--   (i)   「偶数」= ある自然数 k について n = 2 * k（EvenNat）。
--   (ii)  「素数」= 2 以上で、約数が 1 と自分自身のみ（PrimeNat、約数による定義）。
--         2 は素数に含まれる。
--   (iii) 「二つの素数」は相異なるとは限らない（p = q を許す）。
--         例：4 = 2 + 2。もし相異なることを要求すれば 4 の時点で主張は偽になるため、
--         この選択は主張の真偽に影響する。
--   (iv)  「4以上」は 4 を含む（4 ≤ n）。
--   (v)   自然数は 0 を含む（Lean の Nat）。ただし 4 ≤ n の条件により影響しない。
--
-- この形式文は証明できていない。sorry 1個が主張全体を負う負債（DEBT）である。
-- 有限個の n について確かめることは、この ∀ 文の証明にはならない。
-- また「前提から決まらない（INDEPENDENT）」ことの証明もないので、そのラベルは付けない。

/-- 偶数：ある自然数 k について n = 2 * k -/
def EvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

/-- 素数：2 以上で、任意の約数 d について d = 1 または d = p -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 定義が空でないことの確認：2 は PrimeNat を満たす（定義の健全性チェック） -/
theorem primeNat_two : PrimeNat 2 := by
  constructor
  · omega
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega

/-- 定義が空でないことの確認：4 は EvenNat を満たす -/
theorem evenNat_four : EvenNat 4 := ⟨2, rfl⟩

/-- 主張そのもの。未証明であり、sorry が全体を負う。 -/
theorem claim3_goldbach :
    ∀ n : Nat, 4 ≤ n → EvenNat n →
      ∃ p q : Nat, PrimeNat p ∧ PrimeNat q ∧ n = p + q := by
  sorry

#print axioms primeNat_two
#print axioms evenNat_four
#print axioms claim3_goldbach
