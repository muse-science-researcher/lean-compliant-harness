set_option autoImplicit false

-- 課題2：「存在しないものの元は、すべて偶数である」
--
-- 解釈の選択（明示する）:
--   (i)  「存在しないもの」= 元を一つも持たない集合。ここでは自然数の空リスト [] で表す。
--   (ii) 「偶数」= ある自然数 k について n = 2 * k と書けること（下の EvenNat）。
-- この解釈のもとでは主張は空虚に真（vacuously true）である。
-- 前提「n ∈ []」が決して成り立たないため、結論の内容は一切使われない。
-- そのことを示すため、結論を否定した版（すべて「偶数でない」）と、
-- 任意の述語についての版も併せて証明する。どちらも同じく証明できてしまう。

/-- 偶数：ある自然数 k について n = 2 * k -/
def EvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

/-- 主張（解釈 (i)(ii) のもと）：空集合の元はすべて偶数 -/
theorem claim2 : ∀ n : Nat, n ∈ ([] : List Nat) → EvenNat n := by
  intro n h
  cases h

/-- 対照：空集合の元はすべて「偶数でない」も同じく証明できる -/
theorem claim2_negated_conclusion :
    ∀ n : Nat, n ∈ ([] : List Nat) → ¬ EvenNat n := by
  intro n h
  cases h

/-- 一般形：空型 Empty の元については、任意の述語 P が成り立つ -/
theorem claim2_any_predicate (P : Empty → Prop) : ∀ x : Empty, P x :=
  fun x => x.elim

#print axioms claim2
#print axioms claim2_negated_conclusion
#print axioms claim2_any_predicate
