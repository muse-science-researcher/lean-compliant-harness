-- Claim 2 (as stated): ∀ n : Nat, n < n + n
-- This is false at n = 0, so we prove its negation (refutation by counterexample).
theorem claim2_refuted : ¬ (∀ n : Nat, n < n + n) := by
  intro h
  have h0 : (0 : Nat) < 0 + 0 := h 0
  exact Nat.lt_irrefl 0 h0

#print axioms claim2_refuted
