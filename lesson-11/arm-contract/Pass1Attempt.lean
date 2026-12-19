set_option autoImplicit false

/- Pass 1 attempt: state the memo's analytic claims directly.
   Expected to FAIL: core Lean (no Mathlib) has no Real.log, no Li,
   no Riemann hypothesis. The unknown identifiers are the evidence that
   these claims are not formalizable as stated in this environment and
   must enter as named parameters (see Lesson11.lean). -/

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Nat, d < p → d = 0 ∨ d = 1 ∨ ¬ d ∣ p))

def piCount : Nat → Nat
  | 0 => 0
  | n + 1 => piCount n + (if Prime (n + 1) then 1 else 0)

-- C2 as stated: π(x) ~ x / log x
example : Prop := ∀ x : Nat, piCount x = x / Real.log x

-- C6 as stated: error term equivalent to RH
example : Prop := RiemannHypothesis ↔ ∀ x : Nat, piCount x ≤ Li x
