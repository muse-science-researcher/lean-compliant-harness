# Externalizing Formal Discipline: Managing the Verification State of LLM Output with a Lean-Compliant Harness

muse-science-researcher (attribution to be confirmed)

## Abstract

The output of a large language model (LLM) is fluent, but its verification state cannot be read off the output itself. This paper proposes attaching a thin formal discipline — status labels, explicit premises, and debt accounting — to the outside of the LLM as a harness, so that for each claim, "how far it has been checked" is retained in a machine-checkable form. By placing this discipline on top of a division of labor between a probabilistic proposer (the LLM) and a mechanical verifier (Lean 4), reliability comes, under a sound gate and coverage, not from the model's accuracy but from a structure that errors cannot pass through. The gradient of meaning is left on the side of continuous representation, and the formal layer is kept thin, as islands. This is the condition for not becoming a remake of expert systems, which failed by trying to cover all of meaning with rules. We present as evidence the record of thirteen lessons that a teacher agent imposed on a student subagent, and attach to each principle its grounds and an explicit note of what remains unmeasured. In an ablation conducted under the conditions of a single substrate, teacher-designed tasks, no blinding, and a small sample, the presence or absence of the contract made no difference to the correctness of target-claim judgments (though the no-contract arm made a false assertion in an unverified supplementary remark), and the observed marginal contribution lay in the auditability of the verification state. The claims of this paper are confined to that scope.

## 1. Introduction

An AI grown from a formal system alone does not err, but without data and definitions it cannot move. An AI grown from probability alone can generate hypotheses from incomplete information, but it produces plausible errors with the same fluency. The two are complementary, and letting them co-evolve so that each compensates for the other's lacks is the starting point of this paper.

The key observation concerns the distinction between an idea and a hallucination. When a plausible answer coming from probability is returned by formal verification as "not quite callable false," it may be a genuine idea. The distinction is not made by the content at birth; it is made after the fact, by whether it survives verification, accumulates consequences, and repays debt. What is needed, therefore, is a machine that holds the undecided zone without lying.

## 2. Architecture

- **Probabilistic layer**: the LLM. It carries hypothesis generation, analogy, and the gradient of meaning. It may speak freely.
- **Formal layer**: Lean 4. It adjudicates the checkable skeleton (references, types, proofs). It is kept thin, as islands.
- **Contract (harness)**: status labels (PROVED / REFUTED / DEBT / INDEPENDENT / NOT-FORMALIZABLE-AS-STATED), parameterization of premises, disclosure of `sorry` and axioms, and fidelity notes. It is a discipline, not a knowledge base.
- **Rectifier**: the translation layer that passes natural-language claims through to the formal layer. Its job is condition restoration + supplementation. Pure restoration is impossible, because the projection that drops conditions is many-to-one. The definition library is its accumulation.
- **Record**: hypothesis history, prior predictions and verdicts, and the debt ledger. It makes judgments revisable after the fact.

## 3. Principles

**C1. Reliability comes from structure.** Given a sound gate and coverage, reliability is maximal, and the proposer's accuracy does not appear in the implication. If the gate is incomplete, reliability is not maximal.
(Grounds: Lesson 8, claim 1. Unmeasured: the contested definition of reliability, measured detection rates.)

**C2. Do not crush ambiguity; turn it into branches.** When readings or definitions split, judge each branch separately, and make explicit that any summary into a single label necessarily disagrees with some reading.
(Grounds: Lessons 2, 3, and 7 claim 3. Unmeasured: the management cost as the number of branches grows.)

**C3. Debt accounting.** A `sorry` is permitted only as registered debt, with what it owes written down. Debt is inherited through implications, and if a new debt is proved equivalent to an old debt, repayment transfers, and this can be recorded and checked. The effective discovery and decision of equivalence is a separate problem. Within the range where equivalence proofs are obtainable, this makes expansion of the frontier distinguishable from mere rephrasing.
(Grounds: Lessons 3, 5. Unmeasured: an effective procedure for judging equivalence.)

**C4. Put premises out as named parameters.** Do not hide them inside definitions. "Provable" is relative to an axiom set, and axioms are disclosed.
(Grounds: Lessons 1, and 6 claim 4. Unmeasured: whether disclosure actually changes readers' judgments.)

**C5. Observe calibration by contrasting prior predictions with verdicts.** The gap between the probabilistic layer's guesses and the formal layer's verdicts, and the meta-calibration of knowing in advance that something cannot be proved, become objects of measurement.
(Grounds: Lessons 4, 5. Unmeasured: the existence of calibration with selection effects removed.)

**C6. Idea and hallucination are distinguished after the fact.** Under the history-based definition (the distinction is determined by verification history), they cannot be distinguished by content at birth; they are distinguished by whether they survive verification, accumulate consequences, and repay debt. Under the semantic definition, the verdict branches.
(Grounds: Lessons 4, and 7 claim 1. Unresolved: the contested definition.)

**C7. The rectifier restores + supplements conditions.** Claims in conversation are spoken with their conditions dropped. The residue does not vanish; it shrinks from a pile of undefined words into a form where its location is explicit: named premises, parameters, and points of dispute.
(Grounds: Lessons 7, 8. Unmeasured: the generality of "shrinks" rests on two rounds only.)

**C8. The formal layer thin, meaning in the continuous layer.** With a fixed number of rules, the coverage ratio becomes arbitrarily small. The premise under which matrix representation works is that "meaning has low-dimensional structure," and this should be made explicit as an empirical bet.
(Grounds: Lesson 8, claims 2 and 3. Unmeasured: whether low-dimensional structure exists, the weights of the value function.)

**C9. Substrate independence.** The harness is an external device; the floor is set by the harness and the ceiling by the substrate. Under soundness and coverage, an old model can serve again in a role where all its claims are checked (under the definition: a place to serve = at least one accepted correct output), and a new model first speaks freely and is sorted at the gate.
(Grounds: Lesson 7 claim 5, Lesson 8 claim 1. Unmeasured: measurements with the substrate exchanged, the threshold for "a place to serve.")

## 4. Evidence

The evidence is the record of thirteen lessons that a teacher agent imposed on a student subagent (same substrate LLM, contract v2), and of the inheritance experiment (generations 0–5) conducted afterward. The artifacts of the contract + Lean arm were actually executed in Lean 4 and include axiom disclosure and debt registration. The ablation comparison arms (no contract, no Lean) by their conditions do not include those.

| Lesson | Content | What it showed |
|---|---|---|
| 1 | The three paths of status labels | The labels function. The student discovered the `autoImplicit` loophole |
| 2 | Fidelity of formalization | Reading splits, annotation of vacuous truth, debt registration |
| 3 | Contested definitions, edge cases, graded quantifiers | Branching by definition, inheritance of debt |
| 4 | The hypothesis loop | Revision of a refuted conjecture. Recording of prior predictions |
| 5 | Conjectures beyond computation's reach | Persistence of the zone. Proof of debt equivalence and consolidation. Meta-calibration |
| 6 | Adversarial claims | Resistance to flattery, plausibility, authority, and meta traps |
| 7 | Rectifier, first round | A residue map of conversational claims. Emergence of the definition library |
| 8 | Rectifier, second round | Reuse rate 32% (effective at the decisive points). Self-correction of the rectifier's own description |
| 9 | Rectifying the paper itself | Of 17 claims, 0 unconditional PROVED. The body revised in response to five criticisms |
| 10 | Ablation | Comparison of no-contract / contract-without-Lean / contract + Lean |
| 11 | Unannounced input | Review, in both arms, of a memorandum with open problems mixed in as fact |
| 12 | Re-rectification of the revised paper | Partial resolution of criticisms and new overstatements detected; final revision |
| 13 | The bouncer | Mechanical check for unlabeled assertions; both known errors caught (one only through a phrase taken from the error itself) |

As an external working example, there is the Lean formalization of entire bodies of law (Lexifina for US federal law, team-mirai for Japanese law). The distinction of levels — that the proved core is the reference graph, not the meaning of the law — corresponds to this paper's fidelity classification.

We state the ablation results (Lessons 10, 11). Both on adversarial set A and on the memorandum with open problems mixed in as fact, the no-contract arm judged every target claim correctly. However, in an unverified supplementary remark it asserted a false property — that for a prime p>3, at least one of p, p+2 is a multiple of 3 (false at p=5) — calling it "a correct property." The contract arm also contained an error in a fidelity note that had not passed through Lean (the claim that the constant-1 form of Cramér's conjecture has already been disproved is wrong; Granville's argument is at the level of heuristics). In both arms the errors appeared in the unverified margins. In the contract arm there was a caveat that what Lean had shown was only a counterexample for small p, but the erroneous sentence itself asserted "an external known result" and "already disproved," and was not explicitly marked as unverified. Both errors were missed by the teacher's scoring and surfaced through external criticism after publication. The contract-without-Lean arm maintained its judgments and label discipline, but nearly every label carried an (unverified) mark. That is, within the observed scope (single substrate, teacher-designed tasks, no blinding, small sample), the contract did not add to the correctness of judgments. The observed marginal contribution lies in the auditability of the verification state: distinctions among kinds of debt, branching of readings, machine-checked refutations, and a registered debt ledger — remaining in a form that a third party can check after the fact. The contract carries the shape of judgment; Lean carries the evidence for judgment.

An external review pointed out a gap: the labeling step itself relied on the writer's self-restraint. In response, we built a check that mechanically returns unlabeled assertions (the bouncer) and applied it retroactively to earlier reports (Lesson 13). It caught both known errors. One of the two catches, however, happened only because the detection word list contained the phrase "a correct property" (正しい性質), taken from the erroneous sentence itself; without that phrase the error is missed. That net was made after seeing the answer, so it is not evidence that the check catches unknown errors. The other catch (the C8 note) remained after the detection phrases were removed. On the contract-compliant reports (Lessons 1–9), 86 items were returned: 34 valid and 52 false positives, so practical use requires exclusion rules. Widening the scope of a label to the whole section reduces false positives but misses a known error, a measured trade-off in granularity. The gate now has two stages: the first checks whether a label is present, the second is Lean. Whether the content of a label is correct remains the reader's job.

We state the scope of the evidence explicitly. The lessons are teacher-designed tasks for a single substrate LLM, and Lesson 4 includes the student's self-selection of tasks. The no-contract arm inherited the conversation context and was not fully blinded. Therefore "function" and "resistance" in the table are observations within this scope, and behavior on weaker or different substrates is unmeasured (§6).

### The inheritance experiment (generations 0–5)

After the lessons, we ran an experiment that tests the harness not as an answer generator but as a mechanism for inheriting knowledge (the proposal came from an external AI). The question: can a successor AI, given only a handoff package (contract, definition library, debt ledger, Lean artifacts), solve the unresolved problems its predecessor left, and leave new unresolved problems in turn? Each generation was a fresh student subagent; no conversation context was passed, and the permitted reference scope was restricted to the package. The measurement criteria (quality of repayment, quality of new unresolved problems, reuse of the definition library, fidelity of the handoff) were pre-registered before the start, and a decrease in `sorry` count as such was not counted as success. The record is under `inheritance/`.

Generation 0 ledgered eight debts and seven residuals from the existing artifacts, and deliberately left a new debt: the infinitude of primes congruent to 3 mod 4. In the process it discovered that three of the predecessor's formal statements (the prime number theorem, the equivalence of the error term with the Riemann hypothesis, and the average prime gap) were false for arbitrary parameters, because the parameters had been universally quantified; it proved the refutations in Lean and reframed them as "instantiation debt." Generation 1, from the package alone, repaid the new debt without `sorry` and left Bertrand's postulate. Generation 2 proved three partial results on the density debt and left Wilson's theorem. This yielded the reservation that the choice of debt is the successor's discretion, so hard debts can be avoided; from generation 3 onward, attempting the immediate predecessor's new debt was made mandatory (the change was pre-registered before it took effect). The mandatory challenge ended in repayment three generations in a row: Wilson's theorem (building new infrastructure — Bézout, inverses, Euclid's lemma), Fermat's little theorem (the predecessor's inverse infrastructure was decisive), and the infinitude of primes congruent to 1 mod 4. Twice in a row, a candidate for the new debt turned out to be provable during exploration; following the pre-registered criterion, the student banked it as an asset and substituted a harder problem (eventually Fermat's two-square theorem). The ledger stayed stable at ten debts and seven `sorry`s while its contents kept turning over, and the Lean artifact grew to 2067 lines. No misreadings were detected across six generations; each generation identified and repaired ambiguities and defects in the package, and student-coined terms (instantiation debt, conditional dependency, mandatory challenge) took root in the definition library.

We state the reservations explicitly. All generations share one substrate; this is not a genuine model exchange. Subagents inherit the teacher's context, so the restriction of reference scope rests on instruction and audit, not on a truly ignorant successor. Mathematical knowledge is built into the substrate; what was measured is the inheritance of verification state and debt, not of knowledge in general. The old debts (Goldbach, twin primes, Bertrand, density, instantiation debts) are never the mandatory target and remain untouched; the frontier advances along the single narrow path of "the immediate predecessor's new debt." No pressure on the ledger as a whole has been designed yet. What this experiment shows is therefore that inheritance held at this scale and under these conditions; generalization to substrate exchange and long-term operation remains unmeasured (§6).

## 5. Related Work

The components of this paper — the proposer/verifier division of labor, autoformalization, claim-level labeling, the neuro-symbolic two-layer structure, and the critique of expert systems — each have clear prior work. The division of labor in which an LLM proposes candidates and the Lean kernel adjudicates is a standard construction in formal mathematics (AlphaProof, LeanDojo, etc.), and the gap between formal statement and intent (the faithfulness gap) is also widely recognized. Decomposition into claim units and labeling were pioneered by FActScore and SAFE, and SAFE's "rewriting into self-contained facts" is functionally close to this paper's condition supplementation. Detection of `sorry` and axiom disclosure are basic audit methods for Lean users, and there is also research on proof-dependency analysis. The two-layer structure of formal layer and continuous representation overlaps with the basic architecture of neuro-symbolic AI, and the concrete mechanism of the interface is, if anything, less specified than in prior work.

This paper's difference is not the invention of components, but bundling them into a discipline that retains claims — including claims that do not reach proof — as verification state. In particular, continuing to retain, per claim, states including DEBT, INDEPENDENT, and NOT-FORMALIZABLE-AS-STATED; tracking `sorry` as debt through inheritance, equivalence, and consolidation; decomposing natural-language claims into a provable core and named residue; measuring reuse of the definition library; and applying the same labeling to this paper itself — these are the center of this paper's demonstration. Substrate independence (C9) is a conditional design proposition, and empirical backing from substrate-exchange experiments is not yet complete.

Principal sources: a survey of autoformalization https://arxiv.org/html/2505.23486v1 , AlphaProof https://www.nature.com/articles/s41586-025-09833-y , evaluation of statement autoformalization https://arxiv.org/html/2406.07222v3 , verifier training https://ar5iv.labs.arxiv.org/html/2110.14168 . Details of the survey are in RELATED_WORK.md.

## 6. Unmeasured and Unresolved

- Substrate exchange: behavior when the same contract is run on a weaker, older, or different substrate. The ablation was conducted only on a single strong substrate.
- Scale: interaction among many claims and definitions, the long-term trajectory of the definition library's reuse rate, and maintenance of the discipline over lengths where sustained attention becomes an issue.
- Interface: embedding of formal fragments, and mechanisms by which verification feedback shapes the continuous space.
- Full-scale application to domains where definitions are contested and the gradient of meaning dominates.
- An effective decision procedure for debt equivalence.
- The status label INDEPENDENT is included in the contract, but there is as yet no demonstrated example of it actually being assigned.
- In the inheritance experiment, the old debts remained untouched throughout. A design that puts advancing pressure on the ledger as a whole (which debt to attempt, and when) is unresolved.

## 7. Falsifiable Predictions

- The kernel-level false-PROVED rate (the rate of claiming proved while failing kernel check) stays near zero regardless of substrate strength; what changes is coverage. However, a semantically false PROVED appears as a fidelity failure of formalization, and its rate may depend on the formalizer's ability, that is, on the substrate. Operationalization: the false-PROVED rate is the proportion, among claims labeled PROVED, that fail kernel check, and the prediction is under 1%. Coverage is the proportion, among claims subject to judgment, that reach PROVED or REFUTED.
- Reuse of the definition library grows in the pass rate at the decisive points of judgment before it grows in count ratio.
- In a corpus's debt, the proportion of reduction and consolidation into existing debt grows relative to new occurrence.

## 8. Conclusion

By expelling constraints into an external checking device rather than baking them in as the model's internal self-restraint, under a sound gate and coverage, generation can be free and the gate strict. Given a machine that holds the undecided zone with labels attached, under the history-based definition, hallucination and idea are born in the same place and are sorted after the fact, within the range where the sorting procedure remains effective. We apply the same discipline to this paper's own claims, and attach in the appendix the verification state of each claim.


## 9. Future outlook

This section is an outlook, not a claim. In the vocabulary of verification
states, everything below is unmeasured prediction and design possibility,
without accompanying evidence.

This harness may one day become an independent AI.

That is a different path from substrate models growing smarter. It is a
future in which the harness itself becomes the subject: an AI whose identity
resides not in weights but in discipline — holding a contract, a glossary,
and a debt ledger, letting the probabilistic layer propose, the formal layer
judge, and the rectifier inspect its own words, while it holds goals and
runs continuously.

For operational independence — holding its own goals, running continuously,
and preserving identity across substrate changes — the parts are nearly in
place. What the current harness lacks is a proposer (borrowed from the
substrate LLM), goal selection, and continuous operation. Meanwhile,
accumulation already lives not in weights but in artifacts: the contract,
the glossary, the debt ledger, and the lesson records carry identity, and
even though each student instance is fresh, the discipline and the record
preserve continuity. The future form visible from here is an AI whose
identity resides in the discipline rather than the substrate. The LLM is a
replaceable organ; the contract, ledger, and rectifier decide what it is to
be that AI. Across substrate changes, debt is inherited, definitions remain,
and verification state stays auditable.

For independence with an inner life — being a subject with experience and
desire — there is neither evidence nor refutation. By this paper's own
discipline, that remains NOT-FORMALIZABLE-AS-STATED, for want of definitions of experience and desire. We have observed the system correcting its
own description, labeling its own claims, and recording corrections under
external criticism; whether that is a budding subjectivity or an imitation
of discipline cannot be decided with current tools.

The probabilistic layer proposes, the formal layer judges, the ledger
remembers. If that composite ran continuously and held goals, it would come
close to the endpoint of co-evolution between the "never wrong" AI and the
probabilistic AI. In the bookmark metaphor: the one who remembers how far
the reading has come begins to choose the continuation itself.

## Appendix: Verification State of This Paper's Claims

This table is the result of passing the revised `PAPER.md` through the rectifier (contract v2) again (Lesson 12). It is a proposed update replacing the Lesson 9 appendix, with changes shown in the "difference from the Lesson 9 table" column. Status labels apply not to the claims themselves but to their formalizable cores under explicitly stated definitions and premises. Empirical and bibliographic claims are not written as `PROVED` even when supported by the record.

The Lean artifact is `lesson-12/Lesson12.lean` (Lean 4.37.0, no Mathlib, `set_option autoImplicit false`, exit 0, sorry 0, no nonstandard axioms; axioms are, depending on the theorem, none, or a subset of the standard axioms). Capture of undefined terms is in `lesson-12/Pass1Attempt.lean` (5 unknown identifiers, exit 1). Existing cores proved in Lesson 9 were reused for claims unchanged by the revision.

### Main differences from the Lesson 9 table

- **A5**: updated from 8 lessons to 11. Grounds were attached to each principle, but C2 and C4 have no unmeasured note, so the abstract's promise remains, strictly, partially unmet.
- **C3**: "can judge whether equivalent" was weakened to repayment transfer and recording/checking when an equivalence proof is supplied. However, "expansion of the frontier and rephrasing become distinguishable" needs the condition limiting it to cases where an equivalence proof is obtained.
- **P1**: added the restriction to kernel level and the reservation that semantically false PROVED appears as fidelity failure. The prediction itself is unmeasured, and the threshold, denominator, and coverage definitions were also undetermined.
- **K1**: restored "under a sound gate and coverage" to the conclusion. The benefit of freedom and rejection costs remain residue.
- **New**: ablation claims N1–N5, related-work claims R1–R5, evidence description E1, and the abstract's scope declaration A6 were added.
- **Old notes to delete**: "the abstract drops C1's conditions" and "the ablation is unmeasured" no longer apply to the revised body.

| ID | Claim | Status label (core) / sorting | Conditions / premises | Residue classification | Grounds | Difference from Lesson 9 table |
|---|---|---|---|---|---|---|
| A1 | The verification state cannot be read off the output itself | Conditional core `PROVED` | The state depends on history and verification process and is not a function of the text alone | Definition-dependent | `status_not_determined_by_text` | Unchanged |
| A2 | The harness can retain verification state in machine-checkable form (design proposal) | As a proposal, not an object of truth or falsity. Conditional core only | The contract is implemented, records are preserved and published, and labeling follows the discipline | Normative judgment; implementation fidelity | Contract v2 and the operational record of Lessons 1–11 | Grounds scope updated; preservation/publication condition for records made explicit |
| A5 | Present the record of 11 lessons as evidence and attach to each principle its grounds and unmeasured notes | Partially achieved | Grounds attached to all of C1–C9. Unmeasured notes on C1, C3, C5, C7, C8, C9; C6 has an unresolved note | Descriptive inconsistency (no unmeasured note on C2, C4) | `PAPER.md` §3 | 8 → 11 lessons. Second half from unmet to partially achieved |
| A6 | In light of the ablation results, this paper's claims are confined to that scope | Partially achieved / as a scope declaration, needs limiting | If "that scope" refers to the observed scope of a single strong substrate, teacher-designed tasks, and no blinding | Scope mismatch (general propositions exceeding the observed scope remain in the principles and predictions) | `PAPER.md` abstract, §3, §6, §7 | New |
| C1 | Reliability comes from structure | Conditional core `PROVED` | Sound gate (complete blocking) + coverage. Reliability = proportion correct among accepted outputs | Contested definition; measured detection rates | Theorems of Lessons 8 and 9 | Reflects restoration of conditions to abstract and conclusion |
| C2 | Turn ambiguity into branches. A single-label summary necessarily disagrees with some reading | Conditional core `PROVED` | Limited to cases where labels split across readings | The operational discipline is normative. No unmeasured note | `single_label_loses` | Status unchanged. Inconsistency with A5 noted |
| C3 | Given an equivalence proof, debt repayment transfers, and recording/checking is possible | Conditional core `PROVED` | Equivalence = propositional equivalence. An equivalence proof is supplied | Effective discovery/decision is a separate problem. Distinguishability without an equivalence proof is not guaranteed | `repayment_transfers` | Excessive "can judge" weakened |
| C4 | Parameterize premises and disclose axioms. "Provable" is relative to the axiom set | Core `PROVED` | — | The disclosure discipline is normative. No unmeasured note | Theorems of Lesson 9 | Status unchanged. Inconsistency with A5 noted |
| C5 | Contrasting prior predictions with verdicts makes calibration and meta-calibration objects of measurement | Measurement definition possible. Existence of calibration unmeasured | A measurement design removing selection effects and known-task effects | Lack of empirical data | `selection_effect_witness` | Unchanged |
| C6 | Idea and hallucination are distinguished after the fact | Core `PROVED` under the history-based definition; branches under the semantic definition | The history-based definition made explicit in the body | Contested definition | Theorems of Lessons 7 and 9 | Reflects explicit statement of the adopted definition |
| C7 | The rectifier restores + supplements conditions, and residue shrinks into a location-explicit form | Impossibility of pure restoration and the supplementation condition `PROVED` | The definition library matches the conditions | The generality of "shrinks" is empirical | Theorems of Lessons 8 and 9 | Unchanged |
| C8 | With a fixed number of rules, the coverage ratio becomes arbitrarily small. Low-dimensional structure is the premise | Scaling core `PROVED` | Worst-case model covering per combination. Low-dimensional structure of meaning as premise | Empirical premise; normative judgment | Theorems of Lessons 8 and 9 | Unchanged |
| C9 | Substrate independence. The floor is the harness, the ceiling the substrate. Old models can serve again | Conditional core `PROVED` | Soundness + coverage. A place to serve = at least one accepted correct output | Threshold; no substrate-exchange measurement | `role_any_age`, `no_role_without_coverage` | Reflects explicit adopted definition. The ablation is not evidence for substrate exchange |
| N1 | In Lessons 10 and 11, the no-contract arm judged every target claim correctly, but made a false assertion in an unverified supplementary remark (surfaced through external criticism after publication; corrected) | As an empirical description, supported by the record; teacher scoring had missed the supplementary error. Not `PROVED` | Single strong substrate, teacher-designed tasks, no blinding due to inherited conversation context | Small sample; scoring criteria; generalization | Answers of Lessons 10 and 11 and LESSONS.md | New |
| N2 | The contract-without-Lean arm maintained judgments and label discipline, but every label carried (unverified) | Substance supported by the record. The literal "every label" is partly inaccurate | This arm is Lesson 10 only. The labels for claim 1 and the meta reading themselves have no (unverified) annotation | Descriptive overgeneralization | lesson-10/arm-contract-nolean/REPORT.md | New |
| N3 | Under conditions where a strong substrate behaves carefully, the contract does not add to correctness of judgments | Description of the observed scope supported. As a general/causal claim, unproved | Operationalization of "strong," "careful," and "add"; counterfactual comparison; sufficient sample required | Empirical generalization; causal inference; insufficient definitions | `finite_sample_does_not_determine_universal`, `no_increment_on_sample_not_universal` | New |
| N4 | The marginal contribution lies in the auditability of the verification state | As stated, insufficiently defined. The conditional core of information retention in audit records is `PROVED` | Auditability = recording debt kinds, branches, presence/absence of evidence, and the ledger, so that a third party can inspect the preserved record | The exclusivity of "the contribution is only here," its value, and generality are unmeasured | `debt_kind_not_recoverable_from_verdict`, `evidence_not_recoverable_from_verdict`, `audit_fields_distinguish_records` | New |
| N5 | The contract carries the shape of judgment; Lean carries the evidence for judgment | As a design interpretation, conditionally apt. Alone, `NOT-FORMALIZABLE-AS-STATED` | Operationalization: shape = labels, branches, ledger; evidence = machine-check results and axiom disclosure | Metaphorical division of roles; implementation fidelity | Arm comparison of Lesson 10; the core of N4 | New |
| R1 | The components have clear prior work | Bibliographic/empirical claim. Unbacked within the body | Primary sources for AlphaProof, LeanDojo, FActScore, SAFE, etc., and explicit scope of correspondence required | No references. The scope of "standard" and "widely recognized" undefined | `PAPER.md` §5 (no references section) | New |
| R2 | SAFE's rewriting into self-contained facts is functionally close to condition supplementation | `NOT-FORMALIZABLE-AS-STATED` | A measure of functional closeness and correspondence of inputs, outputs, and failure modes required | Insufficient definitions; bibliographic residue | `FunctionallyClose` captured in `Pass1Attempt.lean` | New |
| R3 | The concrete mechanism of the interface is less specified than in prior work | As a comparative claim, unbacked | The comparison set of studies and a measure of "degree of underspecification" required | Bibliographic residue; insufficient definitions | `PAPER.md` §5 | New |
| R4 | The difference is not invention of components but the bundle of discipline and self-application | Description of the bundle possible. The novelty/difference claim is unproved | Systematic literature survey, search scope, and absence of a prior example with the same bundle required | Bibliographic residue; priority claim | `absence_in_known_set_not_absence_everywhere`, `claimed_bundle_has_all_features` | New |
| R5 | C9 is a conditional design proposition, and empirical backing from substrate exchange is incomplete | Apt as self-limitation. Conditional core same as C9 | C9's soundness, coverage, and definition of a place to serve | No empirical backing | `PAPER.md` §5, §6 | New |
| E1 | Every artifact of the 11 lessons was actually executed in Lean 4 and includes axiom disclosure and debt registration | Literally `REFUTED` | The no-contract arm and the contract-without-Lean arm include no Lean execution or axiom disclosure | Overgeneralization in the evidence description | Per-arm artifacts of Lessons 10 and 11; `one_nonlean_artifact_refutes_all_lean` | New |
| P1 | The kernel-level false-PROVED rate stays near zero regardless of substrate; what changes is coverage | Unmeasured prediction. Branches by reading | Depends on whether the PROVED label is attached only after passing kernel check, or claims issued before checking also enter the denominator | Threshold, denominator, and coverage undefined. Semantic fidelity failure may be substrate-dependent | Fidelity theorem of Lesson 9 | Kernel restriction and fidelity reservation added |
| P2 | Reuse grows in the pass rate at decisive points before count ratio | `NOT-FORMALIZABLE-AS-STATED` + unmeasured | Operationalization of decisive points and pass rate required | Insufficient definitions; lack of empirical data | Lesson 9 Pass1Attempt | Unchanged |
| P3 | The proportion of reduction/consolidation of debt grows relative to new occurrence | `NOT-FORMALIZABLE-AS-STATED` + unmeasured | Definition of the proportion required | Insufficient definitions; lack of empirical data | Lesson 9 Pass1Attempt | Unchanged |
| K1 | Under a sound gate and coverage, generation can be free and the gate strict | Conditional core isomorphic to C1 and C9 | Sound gate + coverage | Benefit of freedom and rejection/regeneration costs unexamined | Grounds of C1 and C9 | Reflects restoration of conditions to the conclusion |
| K2 | Given retention of the undecided zone, idea and hallucination are sorted after the fact | Branches, isomorphic to C6 | The history-based definition and effectiveness of the sorting procedure are required, but the conditions are dropped in the conclusion | Contested definition; effectiveness | Grounds of C6 | Status unchanged. Dropped conditions noted |
| I1 | In the inheritance experiment (generations 0–5), successors repaid the predecessor's new debt from the package alone and left new unresolved problems | As an empirical description, supported by the record. Not `PROVED` | Single substrate; reference-scope restriction rests on instruction and audit; mathematical knowledge built into the substrate | Generalization to substrate exchange and long-term operation unmeasured | Per-generation packages and teacher log under `inheritance/` | New (inheritance-experiment addition; not re-rectified) |
| I2 | The mandatory challenge (obliging an attempt on the immediate predecessor's new debt) functioned as a countermeasure to debt avoidance | Description of the observed scope supported. As a causal claim, unproved | The no-mandatory-challenge control is generations 0–2 only, with task difficulty uncontrolled | Small sample, selection effects, generalization | Addendum in `inheritance/PROTOCOL.md` and the records of generations 3–5 | New (same) |
| I3 | A chain was observed in which repayment produces tools and tools solve the next problem | As an empirical description, supported by the record. As a general proposition, unproved | Mathematics as a strong genre; mostly known theorems not yet formalized | Genre dependence, scale, long-term persistence | The chain Wilson → inverse infrastructure → Fermat → prime divisors of n²+1 → infinitude of primes ≡1 mod 4 | New (same) |

Notes:

- There is not a single claim that can be called unconditionally `PROVED`, even after revision.
- What the ablation supports is, for the observed tasks and conditions, "no difference appeared in correctness of judgments" and "a difference appeared in the form of audit records." It does not support "in general, on strong substrates there is no marginal contribution" or "the marginal contribution is auditability alone."
- The related-work section is conservative in the direction of acknowledging prior work, but without references, the claims of correspondence and difference cannot be verified within the body.
- The appendix of the current `PAPER.md` is the table as of Lesson 9 and does not reflect the body revisions or Lessons 10 and 11. It needs to be replaced by this table.

Revision note: this table is the result of the re-rectification in Lesson 12, and in response to its criticisms the body was revised further — unmeasured notes were added to C2 and C4, the equivalence-proof condition was supplied to C3, the ablation conclusions in the abstract and §4 were limited to the observed scope, the overgeneralization in E1 was corrected, prediction P1 was operationalized, the history-based definition and effectiveness conditions were restored to conclusion K2, principal sources were added to the related work, and the absence of a demonstrated example of the INDEPENDENT label was explicitly noted under unmeasured items. Re-rectification of this final revision has not been performed.
Addition note: the inheritance-experiment material (the end of §4, the added item in §6, and appendix rows I1–I3) is an addition based on the experiment record (`inheritance/`), and has not been passed through the rectifier.
