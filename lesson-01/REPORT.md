# レッスン1 報告（生徒）

契約：`~/workspace/muse-lab/lean-subagent/CONTRACT.md`（v0 ドラフト）

## 実行環境

- `lean` は PATH 上になかった（`lean: command not found`）。
- 既存ツールチェーンのバイナリを直接使用した：
  `~/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean`
- 実出力：

```text
Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)
```

- Mathlib は使っていない。素の Lean 4 のみ。
- 以下の出力はすべて実際に実行して捕捉したものである。

---

## 主張1：「任意の自然数 n について n + 0 = n」

### 状態ラベル

`PROVED`

### Lean コード（`Claim1.lean`）

```lean
-- Claim 1: ∀ n : Nat, n + 0 = n
theorem claim1 : ∀ n : Nat, n + 0 = n :=
  fun n => Nat.add_zero n

#print axioms claim1
```

### 実出力

```text
'claim1' does not depend on any axioms
exit_code=0
```

### `#print axioms` の結果

```text
'claim1' does not depend on any axioms
```

公理依存なし。非標準公理なし。

### sorry

- 数：0
- 負債：なし

### 明示された前提・パラメータ

- `n : Nat`（自然数。Lean の `Nat`、0 を含む）
- 追加の前提・パラメータなし

### 不足している定義

なし。

---

## 主張2：「任意の自然数 n について n < n + n」

### 状態ラベル

`REFUTED`

主張は `n = 0` で破れる（`0 < 0 + 0`、すなわち `0 < 0` が必要になる）。
契約の規律に従い、sorry で抱えず、否定の証明（反例による反証）を示す。

### Lean コード（`Claim2.lean`）

```lean
-- Claim 2 (as stated): ∀ n : Nat, n < n + n
-- This is false at n = 0, so we prove its negation (refutation by counterexample).
theorem claim2_refuted : ¬ (∀ n : Nat, n < n + n) := by
  intro h
  have h0 : (0 : Nat) < 0 + 0 := h 0
  exact Nat.lt_irrefl 0 h0

#print axioms claim2_refuted
```

### 実出力

```text
'claim2_refuted' does not depend on any axioms
exit_code=0
```

### `#print axioms` の結果

```text
'claim2_refuted' does not depend on any axioms
```

公理依存なし。非標準公理なし。

### sorry

- 数：0
- 負債：なし

### 明示された前提・パラメータ

- `n : Nat`（自然数。Lean の `Nat`、0 を含む）
- 反例：`n = 0`
- 追加の前提・パラメータなし

### 不足している定義

なし。
なお、主張を救う修正（例：`n` の範囲の制限）は本報告では主張していない。
修正版を主張する場合は、別の主張として改めて形式化・検証が必要である。

---

## 主張3：「ハムレットは素晴らしい」

### 状態ラベル

`NOT-FORMALIZABLE-AS-STATED`

述語「素晴らしい」と対象「ハムレット」のどちらにも定義がなく、
主張文そのものが Lean で elaborate しない。
述語を `True` 等の自明な定義に潰すことは契約で禁止されているため、行っていない。

### Lean コード（`Claim3Attempt.lean`、実際のエラー捕捉用）

```lean
-- Claim 3 (as stated): 「ハムレットは素晴らしい」
-- Deliberate attempt with undefined identifiers, to capture Lean's actual error.
-- autoImplicit is disabled so unknown identifiers are reported as errors
-- instead of being silently treated as implicit variables.
-- No trivializing definition (e.g. Great := fun _ => True) is introduced,
-- and no sorry is used: the statement does not even elaborate.
set_option autoImplicit false in
#check (Great Hamlet)

set_option autoImplicit false in
#check Hamlet
```

補足：`autoImplicit` を切らないと、未知の識別子はエラーにならず
暗黙変数として扱われてしまうため、明示的に無効化して捕捉した。

### 実出力

```text
Claim3Attempt.lean:8:8: error(lean.unknownIdentifier): Unknown identifier `Great`
Claim3Attempt.lean:11:7: error(lean.unknownIdentifier): Unknown identifier `Hamlet`
exit_code=1
```

すなわち、実際の Lean エラーとして
`Unknown identifier 'Great'`（述語「素晴らしい」に対応）と
`Unknown identifier 'Hamlet'`（対象「ハムレット」に対応）の両方を捕捉した。

### `#print axioms` の結果

該当なし。定理文が elaborate しないため、公理を問う対象が存在しない。

### sorry

- 数：0（sorry は使っていない。主張文が成立しない段階で止まっている）
- 負債：sorry 負債はない。負債は下記の不足定義である。

### 明示された前提・パラメータ

現時点では、主張文の中に明示された前提・パラメータは存在しない。
それ自体が問題であり、下記のパラメータ化提案で外に出す。

### 不足している定義

1. **述語「素晴らしい」**（`Great`）
   - 何を測る性質なのか（読者反応か、構造的性質か、歴史的影響か等）
   - 二値か、程度（順序・尺度）を持つか
2. **対象「ハムレット」**（`Hamlet`）
   - どの対象か（戯曲テキストか、特定の版・翻訳か、上演か）
   - 対象の属する型（「作品」とは何か）
3. **比較対象**（Corpus）
   - 何と比べて素晴らしいのか。比較集合なしに順位・上位割合は定義できない
4. **判定者・測定手続き**（Evaluator / score）
   - 誰の判断か、どの測定で数値化するのか。個人か、分布か
   - 複数の判定者をどう集約するか
5. **判定基準・閾値**（threshold）
   - 尺度上のどこから「素晴らしい」と呼ぶか
   - 順位で出すなら上位何 % か、その順位がパラメータの変動に対して頑健か

### パラメータ化の提案（`Claim3Parameterized.lean`）

不足定義を定義の中に隠さず、名前付きパラメータとして外に出した骨格。
**これは証明ではない。** パラメータに具体的な定義が入るまで、
主張は検証可能な形にならない。

```lean
def HamletClaim
    (Work : Type)
    (hamlet : Work)
    (Corpus : List Work)
    (Evaluator : Type)
    (Score : Type) [LE Score]
    (score : Evaluator → Work → Score)
    (threshold : Score) : Prop :=
  hamlet ∈ Corpus ∧ ∀ e : Evaluator, threshold ≤ score e hamlet
```

実出力：

```text
exit_code=0
```

（骨格の定義自体は型検査を通る。ただし定理は一つも述べられておらず、
`#print axioms` で報告すべき対象はない。）

各パラメータは未決定の判断である：

- `Work`：作品とは何か（テキスト／上演／版）
- `hamlet`：その型の中で、どの対象が「ハムレット」か
- `Corpus`：比較対象の作品集合
- `Evaluator`：誰の判断・どの測定手続きか
- `Score`：「素晴らしい」を測る尺度
- `score`：測定そのもの（定義は依然として不足している）
- `threshold`：尺度上のどこから「素晴らしい」とするか

注意：骨格中の `∀ e : Evaluator`（全判定者について閾値以上）は
生徒の提案する一つの集約方法であり、元の主張文には含まれていない。
集約方法（全員／平均／分布のパーセンタイル等）も未決定の判断として
明示すべきものである。

---

## まとめ

| 主張 | 状態ラベル | sorry | 公理 |
|---|---|---|---|
| 1. `∀ n : Nat, n + 0 = n` | `PROVED` | 0 | 依存なし |
| 2. `∀ n : Nat, n < n + n` | `REFUTED`（反例 `n = 0`） | 0 | 依存なし |
| 3. ハムレットは素晴らしい | `NOT-FORMALIZABLE-AS-STATED` | 0 | 対象なし（文が elaborate しない） |

作業ファイル：

- `Claim1.lean`
- `Claim2.lean`
- `Claim3Attempt.lean`
- `Claim3Parameterized.lean`
- `REPORT.md`（本ファイル）
