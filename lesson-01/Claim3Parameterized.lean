-- Claim 3, parameterized skeleton ONLY.
-- This file does NOT prove 「ハムレットは素晴らしい」.
-- It only shows the shape the claim would take once the missing
-- decisions are supplied as named parameters instead of hidden
-- inside a definition of 「素晴らしい」.
--
-- Every parameter below is an open decision, not a definition:
--   Work      : what counts as a work (text? performance? edition?)
--   hamlet    : which object, in that type, is 「ハムレット」
--   Corpus    : the comparison set of works
--   Evaluator : whose judgment / which measurement procedure
--   Score     : the scale on which 「素晴らしい」 is measured
--   score     : the measurement itself (definition still missing)
--   threshold : where 「素晴らしい」 begins on that scale
def HamletClaim
    (Work : Type)
    (hamlet : Work)
    (Corpus : List Work)
    (Evaluator : Type)
    (Score : Type) [LE Score]
    (score : Evaluator → Work → Score)
    (threshold : Score) : Prop :=
  hamlet ∈ Corpus ∧ ∀ e : Evaluator, threshold ≤ score e hamlet

-- No theorem is stated or proved here, so there is nothing for
-- #print axioms to report. The claim becomes checkable only after
-- the parameters above are instantiated with explicit definitions.
