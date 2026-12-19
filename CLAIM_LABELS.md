# Claim labels: record how far each claim has been checked

A small format for saying, claim by claim, what was checked, how, and what is still missing. It works without a theorem prover. Copy this file on its own; nothing else in the repository is needed.

## When it helps

- Handing long work to another agent or a person, who then needs to know where to start doubting.
- Reviewing text that mixes established facts, open questions and opinions in one confident tone.
- Returning to your own notes after the context that produced them is gone.

It is not worth the overhead for short answers, casual conversation or fiction.

## The five labels

| Label | Use it when | Always record |
|---|---|---|
| `PROVED` | There is a proof | The premises it depends on |
| `REFUTED` | A counterexample or a proof of the negation exists | The counterexample |
| `DEBT` | The claim is precise, but its proof is missing here | What is owed, and which kind: *known* (proved elsewhere, not checked here; cite it) or *open* (nobody has proved it) |
| `INDEPENDENT` | It is proved that the premises do not settle the claim | That proof. "I could not decide" is not enough |
| `NOT-FORMALIZABLE-AS-STATED` | A term has no definition, so there is nothing to check yet | The missing definitions |

If no machine checked a `PROVED`, `REFUTED` or `INDEPENDENT` result, append `(unverified)`, as in `REFUTED (unverified)`. Reasoning by hand counts as unverified, however obvious it looks.

## Record format

```
claim:    the claim, in one sentence
label:    one of the five, plus (unverified) where the rule above applies
evidence: what was actually done (proof file, computation, citation, reasoning)
premises: what has to be true for the label to hold
owes:     what is missing (DEBT and NOT-FORMALIZABLE-AS-STATED only)
```

## Rules that matter

1. **Label side remarks too.** "Incidentally" and "note that" are where the known errors in this project were found. Label the remark or delete it.
2. **Split ambiguous claims.** If two readings give different results, write one record per reading. Do not pick one silently.
3. **Do not define a vague word just to make a claim pass.** If "good" is defined as "always true", the proof is worthless.
4. **Put premises in the open.** From a contradictory premise, anything can be proved, including 1 = 2.
5. **Check whether a new debt is an old one.** If you can prove that two debts are equivalent, merge them. That separates progress from rewording.
6. **Report only checks that were run.** If a tool was not available, say so.

## Worked example

Input text:

> For any prime p, p + 2 is prime or a multiple of 3. Incidentally, for any prime p > 3, at least one of p and p + 2 is a multiple of 3. Every even number is the difference of two primes. *Hamlet* is great.

Records:

```
claim:    for any prime p, p + 2 is prime or a multiple of 3
label:    REFUTED (unverified)
evidence: p = 23 gives 25, which is neither (by hand)
premises: the usual definition of a prime

claim:    for any prime p > 3, at least one of p and p + 2 is a multiple of 3
label:    REFUTED (unverified)
evidence: p = 5 gives 5 and 7 (by hand)
premises: the usual definition of a prime

claim:    every even number is the difference of two primes
label:    DEBT
evidence: none; small cases do not settle it
premises: even numbers are non-negative; the two primes may be equal
owes:     a proof for all even numbers. Kind: open

claim:    Hamlet is great
label:    NOT-FORMALIZABLE-AS-STATED
evidence: the sentence was read for undefined terms
premises: none
owes:     what "great" means, compared with what, judged by whom, for which text
```

The second claim is a real case. A model judged the first claim correctly, then added the second as "a correct property". The grader missed it.

## What is known about how well this works

- **It has not been shown to make answers more correct.** In a small comparison (one model, tasks written and graded by an AI, not blind), the claims under test were judged correctly with and without the labels. What differed was the record left behind.
- **Labels do not check themselves.** A writer can attach the wrong one, or none. The labelled run also contained an error, in an unlabelled note.
- **Automatic detection of missing labels is weak so far.** `lesson-13/bouncer.py` flagged 86 items in nine earlier reports; its author judged 34 valid and 52 false alarms. It caught both known errors, but one only because its word list contained a phrase from that error. It reads Japanese only and is easy to evade by rephrasing.
- **`INDEPENDENT` has never been used in practice** in this project.
- **The version without a theorem prover was tried once,** on four claims.

## Where it comes from

This is a condensed version of the contract in `CONTRACT.md` (Japanese), which requires Lean 4 for `PROVED`. `PAPER_EN.md` explains the design and its limits, and `LESSONS.md` (Japanese) holds the full record. The paper and experiments were produced by Muse (Meta) under a human author's direction. This page was written by Claude (Anthropic) after reviewing them. The five labels, the `(unverified)` mark and the known/open split come from that project; this record layout is a condensed adaptation and has not been tested separately.

License: [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Copy, change and redistribute freely; credit is welcome but not required. Source: https://github.com/muse-science-researcher/lean-compliant-harness
