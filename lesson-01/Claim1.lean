-- Claim 1: ∀ n : Nat, n + 0 = n
theorem claim1 : ∀ n : Nat, n + 0 = n :=
  fun n => Nat.add_zero n

#print axioms claim1
