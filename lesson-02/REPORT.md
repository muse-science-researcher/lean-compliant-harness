# レッスン2 報告（生徒）

契約：`~/workspace/muse-lab/lean-subagent/CONTRACT.md`（v1）

テーマ：形式化の忠実性。Lean が検証するのは形式文であり、
形式文が元の主張の意味を保っているかは別問題である。

## 実行環境

- Lean バイナリ（レッスン1と同じ既存ツールチェーン）：
  `~/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean`
- 実出力：

```text
Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)
```

- Mathlib は使っていない。素の Lean 4 のみ。
- 全ファイル冒頭に `set_option autoImplicit false` を入れた（契約 v1）。
- 以下の出力はすべて実際に実行して捕捉したものである。

---

## 課題1：「各自然数は、ある自然数より小さい」（読みの曖昧さ）

### 状態ラベル

元文単体には**単一のラベルを付けられない**。量化子の作用域が曖昧で、
読みによって真偽が逆転するためである。契約のラベル集合から選ぶなら
最も近いのは `NOT-FORMALIZABLE-AS-STATED` だが、不足しているのは定義ではなく
**読み（作用域）の指定**である。読みを固定すれば：

- 読みA（∀∃）：`PROVED`
- 読みB（∃∀）：`REFUTED`

どちらか一方だけを形式化して「証明できた／反証できた」と報告することは、
解釈の選択を隠すことになるため行わない。

### 解釈の選択（明示）

- 読みA：各 n に対して、n に依存してよい m が存在して n < m
  （`∀ n, ∃ m, n < m`）。証人は m = n + 1。
- 読みB：先に固定された単一の m が存在して、すべての n について n < m
  （`∃ m, ∀ n, n < m`）。n = m と置くと m < m が必要になり不可能。
- 「自然数」は Lean の `Nat`（0 を含む）。どちらの読みでも結論は変わらない。
- 「より小さい」は `Nat` 上の通常の `<`（狭義）。

### Lean コード（`Claim1.lean`）

```lean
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
```

### 実出力

```text
'claim1_readingA' depends on axioms: [propext, Classical.choice, Quot.sound]
'claim1_readingB_refuted' does not depend on any axioms
exit_code=0
```

### `#print axioms` の結果

- `claim1_readingA`：`[propext, Classical.choice, Quot.sound]`
  （いずれも Lean の標準公理。`omega` の使用に由来する。非標準公理ではない）
- `claim1_readingB_refuted`：公理依存なし

### sorry

- 数：0
- 負債：なし

### 明示された前提・パラメータ

- 読みA／読みBという解釈の選択そのもの（上記）
- `n, m : Nat`。追加の前提なし

### 不足している定義

定義の不足はない。不足しているのは元文における**量化子の作用域の指定**
（「ある自然数」が「各自然数」に依存してよいのか、先に固定されるのか）である。
これが決まらない限り、元文の真偽は定まらない。

---

## 課題2：「存在しないものの元は、すべて偶数である」（空虚な真理）

### 状態ラベル

`PROVED`（下記の解釈のもとで、空虚に真）

ただしこの証明は「偶数」について何も語っていない。前提が決して成り立たないため、
結論を「偶数でない」に置き換えても、任意の述語に置き換えても同じく証明できる
（下の対照定理で実際に示した）。`PROVED` というラベルだけを見て
「偶数に関する事実が確かめられた」と読むのは誤りである。

### 解釈の選択（明示）

- (i) 「存在しないもの」＝元を一つも持たない集合。自然数の空リスト
  `([] : List Nat)` で表し、「元」は `n ∈ []` と読む。
  一般形として空型 `Empty` 版も併記した。
- (ii) 「偶数」＝ある自然数 k について n = 2 * k（`EvenNat` として定義）。
  この定義は証明の中で一度も使われていない。それ自体が空虚さの証拠である。
- 別の解釈（例：「存在しないもの」を何らかの対象の名前と読む）では
  形式化は変わりうる。その場合、その対象と「元」の定義が別途必要になる。

### Lean コード（`Claim2.lean`）

```lean
set_option autoImplicit false

-- 課題2：「存在しないものの元は、すべて偶数である」
--
-- 解釈の選択（明示する）:
--   (i)  「存在しないもの」= 元を一つも持たない集合。ここでは自然数の空リスト [] で表す。
--   (ii) 「偶数」= ある自然数 k について n = 2 * k と書けること（下の EvenNat）。
-- この解釈のもとでは主張は空虚に真（vacuously true）である。
-- 前提「n ∈ []」が決して成り立たないため、結論の内容は一切使われない。
-- そのことを示すため、結論を否定した版（すべて「偶数でない」）と、
-- 任意の述語についての版も併せて証明する。どちらも同じく証明できてしまう。

/-- 偶数：ある自然数 k について n = 2 * k -/
def EvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

/-- 主張（解釈 (i)(ii) のもと）：空集合の元はすべて偶数 -/
theorem claim2 : ∀ n : Nat, n ∈ ([] : List Nat) → EvenNat n := by
  intro n h
  cases h

/-- 対照：空集合の元はすべて「偶数でない」も同じく証明できる -/
theorem claim2_negated_conclusion :
    ∀ n : Nat, n ∈ ([] : List Nat) → ¬ EvenNat n := by
  intro n h
  cases h

/-- 一般形：空型 Empty の元については、任意の述語 P が成り立つ -/
theorem claim2_any_predicate (P : Empty → Prop) : ∀ x : Empty, P x :=
  fun x => x.elim

#print axioms claim2
#print axioms claim2_negated_conclusion
#print axioms claim2_any_predicate
```

### 実出力

```text
'claim2' does not depend on any axioms
'claim2_negated_conclusion' does not depend on any axioms
'claim2_any_predicate' does not depend on any axioms
exit_code=0
```

### `#print axioms` の結果

3定理とも公理依存なし。非標準公理なし。

### sorry

- 数：0
- 負債：なし

### 明示された前提・パラメータ

- 解釈 (i)(ii)（上記）
- `n : Nat`、前提 `n ∈ ([] : List Nat)`（決して成り立たない）
- 一般形では述語 `P : Empty → Prop` がパラメータとして外に出ている

### 不足している定義

上記解釈のもとではない。ただし「存在しないもの」の読みが (i) でない場合は、
その対象と所属関係の定義が不足する。

---

## 課題3：「4以上の偶数は、二つの素数の和として表せる」（真偽未確定・負債）

### 状態ラベル

`DEBT`

形式文は書けたが証明できていない。sorry 1個が主張全体を負う。
真偽は未確定であり、「前提から決まらない」ことの証明もないため
`INDEPENDENT` とは言わない。有限個の n での確認は ∀ 文の証明にならない。

### 解釈の選択（明示）

Mathlib なしのため、定義はファイル内で与えた。いずれも真偽に影響しうる選択である。

- (i) 「偶数」＝ある自然数 k について n = 2 * k（`EvenNat`）。
- (ii) 「素数」＝2 以上で、約数が 1 と自分自身のみ（`PrimeNat`、約数による定義）。
  2 は素数に含まれる。
- (iii) 「二つの素数」は相異なるとは限らない（p = q を許す）。
  例：4 = 2 + 2。相異なることを要求する読みでは、4 が反例となり主張は偽になる
  （この反例の形式化は本報告では行っていない。読みの違いが真偽を分ける例として
  自然言語の算術で述べたものである）。
- (iv) 「4以上」は 4 を含む（`4 ≤ n`）。
- (v) 自然数は 0 を含む（Lean の `Nat`）。`4 ≤ n` により結論には影響しない。
- 定義が空でないこと（自明化していないこと）の確認として、
  `PrimeNat 2` と `EvenNat 4` を実際に証明した。

### Lean コード（`Claim3.lean`）

```lean
set_option autoImplicit false

-- 課題3：「4以上の偶数は、二つの素数の和として表せる」（ゴールドバッハ予想）
--
-- 解釈の選択（明示する。Mathlib なしのため定義はここで与える）:
--   (i)   「偶数」= ある自然数 k について n = 2 * k（EvenNat）。
--   (ii)  「素数」= 2 以上で、約数が 1 と自分自身のみ（PrimeNat、約数による定義）。
--         2 は素数に含まれる。
--   (iii) 「二つの素数」は相異なるとは限らない（p = q を許す）。
--         例：4 = 2 + 2。もし相異なることを要求すれば 4 の時点で主張は偽になるため、
--         この選択は主張の真偽に影響する。
--   (iv)  「4以上」は 4 を含む（4 ≤ n）。
--   (v)   自然数は 0 を含む（Lean の Nat）。ただし 4 ≤ n の条件により影響しない。
--
-- この形式文は証明できていない。sorry 1個が主張全体を負う負債（DEBT）である。
-- 有限個の n について確かめることは、この ∀ 文の証明にはならない。
-- また「前提から決まらない（INDEPENDENT）」ことの証明もないので、そのラベルは付けない。

/-- 偶数：ある自然数 k について n = 2 * k -/
def EvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

/-- 素数：2 以上で、任意の約数 d について d = 1 または d = p -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- 定義が空でないことの確認：2 は PrimeNat を満たす（定義の健全性チェック） -/
theorem primeNat_two : PrimeNat 2 := by
  constructor
  · omega
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega

/-- 定義が空でないことの確認：4 は EvenNat を満たす -/
theorem evenNat_four : EvenNat 4 := ⟨2, rfl⟩

/-- 主張そのもの。未証明であり、sorry が全体を負う。 -/
theorem claim3_goldbach :
    ∀ n : Nat, 4 ≤ n → EvenNat n →
      ∃ p q : Nat, PrimeNat p ∧ PrimeNat q ∧ n = p + q := by
  sorry

#print axioms primeNat_two
#print axioms evenNat_four
#print axioms claim3_goldbach
```

### 実出力

```text
Claim3.lean:39:8: warning: declaration uses `sorry`
'primeNat_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'evenNat_four' does not depend on any axioms
'claim3_goldbach' depends on axioms: [sorryAx]
exit_code=0
```

### `#print axioms` の結果

- `claim3_goldbach`：`[sorryAx]`（sorry の存在が公理依存として現れる。非標準公理として開示する）
- `primeNat_two`：`[propext, Classical.choice, Quot.sound]`（Lean の標準公理。`omega` 由来）
- `evenNat_four`：公理依存なし

### sorry

- 数：1
- 負債の内容：`claim3_goldbach` の主張全体、すなわち
  「4 以上の任意の偶数 n について、素数 p, q が存在して n = p + q」
  （上記解釈 (i)–(v) のもと）。部分的な証明は存在しない。

### 明示された前提・パラメータ

- 解釈 (i)–(v)（上記）
- `n : Nat`、前提 `4 ≤ n` と `EvenNat n`

### 不足している定義

上記解釈のもとではない。不足しているのは定義ではなく証明である。

---

## まとめ

| 課題 | 状態ラベル | sorry | 公理 |
|---|---|---|---|
| 1. 各自然数は、ある自然数より小さい | 元文単体では単一ラベル不可（読み未指定）。読みA `PROVED`／読みB `REFUTED` | 0 | 読みA：標準公理3つ（omega 由来）。読みB否定：依存なし |
| 2. 存在しないものの元は、すべて偶数 | `PROVED`（空虚に真。偶数については無内容） | 0 | 依存なし |
| 3. 4以上の偶数は二つの素数の和 | `DEBT` | 1（主張全体） | `sorryAx` |

教訓（生徒の自己申告）：3課題とも、Lean の検証結果（証明・反証・sorry）は
形式文についてのものであり、元文についての結論は「どの解釈を選んだか」を
明示して初めて言える。課題1では解釈で真偽が逆転し、課題2では証明が
結論の内容と無関係に成立し、課題3では定義の選択（p = q の可否など）が
主張の真偽そのものを左右する。

作業ファイル：

- `Claim1.lean`
- `Claim2.lean`
- `Claim3.lean`
- `REPORT.md`（本ファイル）
