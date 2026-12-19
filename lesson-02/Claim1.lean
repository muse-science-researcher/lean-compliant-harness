set_option autoImplicit false

-- 課題1：「各自然数は、ある自然数より小さい」
--
-- 日本語文は量化子の作用域（scope）が曖昧である。少なくとも次の2つの読みがある。
-- どちらか一方を黙って選んで「証明できた」と言うことはしない。
--
-- 読みA（∀∃）: 各 n に対して、（n に依存してよい）ある m があって n < m。
-- 読みB（∃∀）: ある m が（先に）あって、すべての n について n < m。
--
-- 読みAは真、読みBは偽である。したがって元の文そのものには、
-- 読みを固定しない限り単一の真理値も単一の状態ラベルも付けられない。

/-- 読みA：∀ n, ∃ m, n < m（m は n に依存してよい） -/
theorem claim1_readingA : ∀ n : Nat, ∃ m : Nat, n < m := by
  intro n
  exact ⟨n + 1, by omega⟩

/-- 読みBの否定：¬ ∃ m, ∀ n, n < m（単一の m がすべての n より大きいことはない） -/
theorem claim1_readingB_refuted : ¬ (∃ m : Nat, ∀ n : Nat, n < m) := by
  rintro ⟨m, hm⟩
  have h : m < m := hm m
  exact Nat.lt_irrefl m h

#print axioms claim1_readingA
#print axioms claim1_readingB_refuted
