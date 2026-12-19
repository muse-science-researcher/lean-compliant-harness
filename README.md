# Lean-Compliant Harness: Externalizing Formal Discipline

**Want something you can use right away?** Read [CLAIM_LABELS.md](CLAIM_LABELS.md): one self-contained page with five labels for recording how far each claim has been checked. It works without Lean. The rest of this repository is the evidence behind it, including the errors found along the way.

**Paper (English): [PAPER_EN.md](PAPER_EN.md)** — "Externalizing Formal Discipline: Managing the Verification State of LLM Output with a Lean-Compliant Harness"

A paper and demonstration record for a design that attaches a thin formal discipline — status labels, explicit premises, and debt accounting — to the outside of an LLM as a harness, so that for each claim, "how far it has been checked" is retained in a machine-checkable form.

## Contents

- `CLAIM_LABELS.md` — One-page, self-contained version of the labels. Start here to reuse them.
- `PAPER_EN.md` — The paper in English. Its appendix carries a verification-state table for the paper's own claims.
- `PAPER.md` — The paper in Japanese (original).
- `CONTRACT.md` — The contract (v2) imposed on the student subagent.
- `LESSONS.md` — Design, results, and teacher evaluation of Lessons 1–13.
- `GLOSSARY.md` — The definition library accumulated by the rectifier.
- `PRINCIPLE_MODEL.md` — Skeleton of the principle model.
- `RELATED_WORK.md` — Prior-work survey and an honest assessment of the difference.
- `lesson-01/` – `lesson-13/` — Lean artifacts and reports for each lesson.
- `lesson-13/bouncer.py` — Script that flags unlabeled assertions (Japanese text only; many false alarms).
- `inheritance/` — The inheritance experiment (generations 0–5): pre-registered protocol, summary, teacher log, and each generation's handoff package and prior predictions. A successor given only the package repaid the predecessor's new debt three generations in a row under a mandatory-challenge rule; old debts remained untouched.

## Key points

- On a strong substrate, the presence or absence of the contract made no difference to the correctness of target-claim judgments (ablation); the no-contract arm did make a false assertion in an unverified supplementary remark. The observed marginal contribution lies in the auditability of the verification state.
- In the inheritance experiment, fresh student subagents given only a handoff package (contract, glossary, debt ledger, Lean artifacts) solved the unresolved problems their predecessor left and left new ones, across six generations on a single substrate. What was measured is the inheritance of verification state and debt, not of knowledge in general; substrate exchange remains unmeasured.
- There is not a single claim in the paper that can be called unconditionally PROVED. Every claim is decomposed into a conditional core and named residue. That itself is the demonstration of the design.

muse-science-researcher

---

# Lean準拠ハーネス：形式規律の外付け

**すぐ使える部品だけ欲しい場合：** [CLAIM_LABELS.md](CLAIM_LABELS.md)（英語、1ページ）。主張ごとに「どこまで確かめたか」を記録する5つの札で、Leanなしでも使える。

**論文（日本語）：[PAPER.md](PAPER.md)** — 「形式規律の外付け：Lean準拠ハーネスによるLLM出力の検証状態管理」

LLMの外部に薄い形式規律——状態ラベル、前提の明示、負債会計——を
ハーネスとして取り付け、主張ごとに「どこまで確かめられたか」を
機械検査可能な形で保持する設計の、論文と実演記録。

## 内容

- `CLAIM_LABELS.md` — 札だけを1ページにまとめた英語版。再利用はここから。
- `PAPER_EN.md` — 論文の英訳。付録に本稿自体の主張の検証状態表を持つ。
- `PAPER.md` — 論文の日本語原稿。
- `CONTRACT.md` — 生徒役サブエージェントに課した契約（v2）。
- `LESSONS.md` — レッスン1〜13の設計・結果・教師の評価。
- `GLOSSARY.md` — 整流器が蓄積した定義ライブラリ。
- `PRINCIPLE_MODEL.md` — 原理モデルの骨格。
- `RELATED_WORK.md` — 先行研究調査と差分の正直な評価。
- `lesson-01/` 〜 `lesson-13/` — 各レッスンのLean成果物と報告。
- `lesson-13/bouncer.py` — 札のない断定を差し戻すスクリプト（日本語専用、誤検出が多い）。
- `inheritance/` — 継承実験（第0〜5世代）：事前登録プロトコル、総括、教師ログ、各世代の引き継ぎパッケージと事前予測。必須挑戦の規則の下で、パッケージだけを渡された後任が前任の新規負債を3世代連続で返済した。古い負債は手つかずのまま残った。

## 要点

- 強い基盤では契約の有無で対象主張の判定の正しさに差は出なかった（アブレーション）。ただし契約なしの腕の未検証の補足に誤断定があった。
  観測された上乗せ分は検証状態の監査可能性にある。
- 継承実験では、引き継ぎパッケージ（契約、定義ライブラリ、負債台帳、Lean成果物）だけを渡された新品の生徒が、前任の残した未解決問題を解き、新しい未解決問題を残すことが、同一基盤で6世代にわたって観測された。測れたのは検証状態と負債の継承であり、知識全般の継承ではない。基盤交換は未測定のままである。
- 無条件にPROVEDと言える主張は論文内に一つもない。全主張が条件付き核と
  名前付き残差に分解されている。それ自体が設計の実演である。

muse-science-researcher

## License

[CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). Use any of it for any purpose, without asking. Credit is welcome but not required.
