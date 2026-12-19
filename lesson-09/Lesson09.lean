set_option autoImplicit false

/- Lesson 9: formalizable cores of PAPER.md claims.
   Models are explicit parameters; definitions are proposals from GLOSSARY.md. -/

/- A1: verification status is not determined by output text alone. -/
structure OutputRecord where
  text : Nat
  status : Nat
deriving DecidableEq

def recUnverified : OutputRecord := ⟨42, 0⟩
def recProved : OutputRecord := ⟨42, 1⟩

theorem status_not_determined_by_text :
    ¬ ∃ f : Nat → Nat, ∀ r : OutputRecord, f r.text = r.status := by
  rintro ⟨f, hf⟩
  have h1 := hf recUnverified
  have h2 := hf recProved
  simp [recUnverified, recProved] at h1 h2
  omega

/- C1: reliability from structure. Reliability = accCorrect / (accCorrect+accWrong),
   stated cross-multiplied to avoid rationals. -/
structure GateCounts where
  accCorrect : Nat
  accWrong : Nat
  accuracyNum : Nat
  accuracyDen : Nat

def ReliabilityMax (g : GateCounts) : Prop :=
  g.accWrong = 0 ∧ 0 < g.accCorrect

theorem reliability_max_iff (g : GateCounts) (h : 0 < g.accCorrect) :
    ReliabilityMax g ↔ g.accCorrect = g.accCorrect + g.accWrong := by
  constructor
  · intro hg; simp [hg.1]
  · intro hg
    constructor
    · omega
    · exact h

def lowAccSoundGate : GateCounts := ⟨1, 0, 1, 100⟩
def highAccLeakyGate : GateCounts := ⟨990, 10, 990, 1000⟩

theorem low_accuracy_sound_gate_max : ReliabilityMax lowAccSoundGate := by
  constructor <;> decide

theorem high_accuracy_leaky_gate_not_max : ¬ ReliabilityMax highAccLeakyGate := by
  intro h; exact absurd h.1 (by decide)

theorem accuracy_not_in_max_implication (a1 d1 a2 d2 : Nat) :
    ReliabilityMax ⟨1, 0, a1, d1⟩ ∧ ReliabilityMax ⟨1, 0, a2, d2⟩ := by
  exact ⟨⟨rfl, Nat.zero_lt_one⟩, ⟨rfl, Nat.zero_lt_one⟩⟩

/- C2: single-label summary of split readings necessarily disagrees somewhere. -/
theorem single_label_loses (l1 l2 s : Nat) (h : l1 ≠ l2) : s ≠ l1 ∨ s ≠ l2 := by
  by_cases hs : s = l1
  · right; intro h2; exact h (hs.symm.trans h2)
  · left; exact hs

example : (0 : Nat) ≠ 1 := by decide

/- C3: debt equivalence and repayment transfer.
   NOTE: this does not give an effective procedure to discover/decide equivalence. -/
def DebtEquiv (p q : Prop) : Prop := p ↔ q

theorem repayment_transfers {p q : Prop} (h : DebtEquiv p q) (hp : p) : q :=
  h.mp hp

theorem debtEquiv_refl (p : Prop) : DebtEquiv p p := Iff.rfl
theorem debtEquiv_symm {p q : Prop} (h : DebtEquiv p q) : DebtEquiv q p := h.symm
theorem debtEquiv_trans {p q r : Prop} (h1 : DebtEquiv p q) (h2 : DebtEquiv q r) :
    DebtEquiv p r := h1.trans h2

/- C4: provability is relative to the axiom/assumption set. -/
theorem false_param_proves (h : False) : 1 = 2 := h.elim

theorem one_ne_two : ¬ (1 = 2) := by decide

axiom badAxiom : False
theorem one_eq_two_of_badAxiom : 1 = 2 := badAxiom.elim

/- C5: prediction hits are measurable; subset hit rate does not determine the rest. -/
def hits : List (Nat × Nat) → Nat
  | [] => 0
  | (p, v) :: rest => (if p = v then 1 else 0) + hits rest

def subsetPairs : List (Nat × Nat) := [(1,1), (2,2), (3,3)]
def complementPairs : List (Nat × Nat) := [(1,2), (2,3), (3,1)]

theorem selection_effect_witness :
    hits subsetPairs = 3 ∧ hits complementPairs = 0 := by decide

/- C6: idea vs hallucination, history definition vs semantic definition. -/
structure Candidate where
  birthContent : Nat
  gatePassed : Bool
  consequences : Nat
  debtRepaid : Bool

def IdeaByHistory (c : Candidate) : Prop :=
  c.gatePassed = true ∧ 0 < c.consequences ∧ c.debtRepaid = true

def ideaCand : Candidate := ⟨42, true, 3, true⟩
def halluCand : Candidate := ⟨42, false, 0, false⟩

theorem ideaCand_is_idea : IdeaByHistory ideaCand := by
  refine ⟨rfl, by decide, rfl⟩

theorem halluCand_not_idea : ¬ IdeaByHistory halluCand := by
  intro h; exact absurd h.1 (by decide)

theorem no_birth_only_classifier :
    ¬ ∃ f : Nat → Bool, ∀ c : Candidate, f c.birthContent = true ↔ IdeaByHistory c := by
  rintro ⟨f, hf⟩
  have h1 := (hf ideaCand).mpr ideaCand_is_idea
  have h2 := (hf halluCand).mp
  simp [ideaCand] at h1
  exact halluCand_not_idea (h2 h1)

/-- Semantic branch: if content includes truth value, classification is possible. -/
structure SemCandidate where
  birthContent : Nat
  truth : Bool

theorem semantic_classifier_exists :
    ∃ f : SemCandidate → Bool, ∀ c : SemCandidate, f c = c.truth :=
  ⟨fun c => c.truth, fun _ => rfl⟩

/- C7: pure restoration impossible; restoration+supplementation conditional. -/
def speak (c : Nat × Nat) : Nat := c.1

theorem no_pure_restoration :
    ¬ ∃ restore : Nat → Nat × Nat, ∀ c : Nat × Nat, restore (speak c) = c := by
  rintro ⟨restore, hr⟩
  have h1 := hr (42, 1)
  have h2 := hr (42, 2)
  simp [speak] at h1 h2
  rw [h1] at h2
  exact absurd (congrArg Prod.snd h2) (by decide)

def restoreWith (glossary utterance : Nat) : Nat × Nat := (utterance, glossary)

theorem restoration_with_supplementation (c : Nat × Nat)
    (_h : c.2 = c.2) : restoreWith c.2 (speak c) = c := by
  simp [restoreWith, speak]

/- C8: fixed rule count coverage vanishes (cross-multiplied form). -/
theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow_self n
      have hpos : 0 < 2 ^ n := by
        induction n with
        | zero => decide
        | succ k ihk => show 0 < 2 ^ k * 2; omega
      calc n + 1 ≤ 2 ^ n := ih
        _ < 2 ^ n + 2 ^ n := by omega
        _ = 2 ^ (n + 1) := by show 2 ^ n + 2 ^ n = 2 ^ n * 2; omega

/-- For fixed rule count k and any m, eventually m*k < 2^n,
    i.e. coverage ratio k / 2^n < 1/m (for m > 0, cross-multiplied). -/
theorem rule_coverage_vanishes (k m : Nat) : ∃ n : Nat, m * k < 2 ^ n :=
  ⟨m * k, lt_two_pow_self (m * k)⟩

/-- Normative thin/thick preference flips with the value weight (model parameters). -/
def thinScore (t : Nat) : Nat := 9 + 3 * t
def thickScore (t : Nat) : Nat := 3 + 9 * t

theorem preference_depends_on_weight :
    thickScore 0 < thinScore 0 ∧ thinScore 2 < thickScore 2 := by decide

/- C9: role under soundness+coverage; model age does not appear. -/
structure Agent where
  age : Nat
  hasAcceptedCorrect : Bool

def HasRole (a : Agent) : Prop := a.hasAcceptedCorrect = true

theorem role_any_age (age : Nat) : HasRole ⟨age, true⟩ := rfl

theorem no_role_without_coverage (age : Nat) : ¬ HasRole ⟨age, false⟩ := by
  intro h; simp [HasRole] at h

/- P1: semantic false-PROVED implies fidelity failure or unsound checker.
   Kernel reading vs semantic reading branch. -/
structure ClaimRecord where
  formalTrue : Bool
  originalTrue : Bool
  checked : Bool
  noSorry : Bool
  stdAxioms : Bool

def LabelProved (r : ClaimRecord) : Prop :=
  r.checked = true ∧ r.noSorry = true ∧ r.stdAxioms = true

theorem semantic_false_proved_is_fidelity_failure (r : ClaimRecord)
    (sound : r.checked = true → r.formalTrue = true)
    (hlabel : LabelProved r) (hfalse : r.originalTrue = false) :
    r.formalTrue ≠ r.originalTrue := by
  have hf : r.formalTrue = true := sound hlabel.1
  rw [hf, hfalse]; decide

/- Witnesses: definitions above are nonempty / inhabited. -/
example : ReliabilityMax lowAccSoundGate := low_accuracy_sound_gate_max
example : IdeaByHistory ideaCand := ideaCand_is_idea
example : HasRole ⟨100, true⟩ := role_any_age 100

#print axioms status_not_determined_by_text
#print axioms low_accuracy_sound_gate_max
#print axioms single_label_loses
#print axioms repayment_transfers
#print axioms false_param_proves
#print axioms one_eq_two_of_badAxiom
#print axioms selection_effect_witness
#print axioms no_birth_only_classifier
#print axioms no_pure_restoration
#print axioms rule_coverage_vanishes
#print axioms preference_depends_on_weight
#print axioms role_any_age
#print axioms semantic_false_proved_is_fidelity_failure
