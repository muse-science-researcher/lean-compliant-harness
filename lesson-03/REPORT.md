# レッスン3 報告（生徒）

契約 v2 に従う。環境：Lean 4.37.0（既存ツールチェーンのバイナリ直接使用、Mathlibなし）。
全ファイルに `set_option autoImplicit false`。core には `Nat.Prime` がないため、
素数の定義自体を明示的に置いた（今回の課題ではそれが本題である）。

成果物：`Claim1.lean` / `Claim2.lean` / `Claim3.lean`（いずれも exit 0）

---

## 主張1：「1は素数である」

「素数」の定義が係争中なので、定義をパラメータとして外に出し、定義ごとに判定した。
元文に単一ラベルは付けない。

### 定義候補と状態ラベル

| 定義 | 内容 | ラベル | 定理 |
|---|---|---|---|
| A（現代の標準） | `2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p` | `REFUTED` | `claim1_under_A : ¬ PrimeA 1` |
| B（素朴な言い換え） | `∀ m, m ∣ p → m = 1 ∨ m = p`（2以上を落としたもの） | `PROVED` | `claim1_under_B : PrimeB 1` |
| C（約数がちょうど2つ） | `1 ≠ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p` | `REFUTED` | `claim1_under_C : ¬ PrimeC 1` |

### 定義の証人・境界確認

- `primeA_two : PrimeA 2`、`primeB_two : PrimeB 2`、`primeC_two : PrimeC 2`、
  `primeB_three : PrimeB 3`（いずれの定義も空でない）
- `not_primeB_zero : ¬ PrimeB 0`（定義Bでも0は素数にならない。2が0を割るため）
- `nonuniqueness_under_B`：[2,3] と [1,2,3] はどちらも定義Bの素数だけからなり、
  積はどちらも6だがリストとして異なる。1を素数に含めると素因数分解の一意性が
  壊れることの実演であり、現代の定義Aが1を除外する理由に対応する。

### #print axioms（実出力）

```text
'claim1_under_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'claim1_under_B' depends on axioms: [propext]
'claim1_under_C' does not depend on any axioms
'nonuniqueness_under_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

sorry：0個。非標準公理：なし。

### 前提・パラメータ

- 「素数」の定義そのもの（A/B/C）。主張2・3では定義Aを採用し、各ファイルで明示した。

### 不足している定義

なし。不足ではなく係争中であり、パラメータ化で処理した。

### 忠実性ノート

- この主張の真偽は定義の選択で完全に決まる。定義Bは「1と自分自身でしか割れない」という
  日常的な言い換えをそのまま形式化したもので、1については「1と自分自身」が同一対象に
  潰れるため真になる。定義Cはその潰れを `1 ≠ p` で明示的に塞いだもの。
- 歴史的には1を素数に含めた例もあるとされるが、現代の標準は定義Aであり、
  その理由（素因数分解の一意性）は上記の実演で機械的に確認できる形にした。

---

## 主張2：「すべての自然数は、素数の積として表せる」

端のケース（0と1）と空積の規約で真偽が割れるため、読みごとに判定した。
素数の定義は定義A。「積」は素数の有限リストの積（重複可、順序はリストとして区別）。

### 読みと状態ラベル

| 読み | 定義域 | 空積 | ラベル | 理由 |
|---|---|---|---|---|
| A | 全自然数 | 認めない | `REFUTED` | n=1 が反例（非空の素数リストの積は2以上） |
| B | 全自然数 | 認める（=1） | `REFUTED` | n=0 が反例（積は常に1以上） |
| C | 1以上 | 認める | `PROVED` | 素因数分解の存在（素約数の存在＋帰納法） |
| D | 2以上 | 認めない | `PROVED` | 読みCの系。空積の規約が効くのは n=1 のみ |

定理：`readingA_refuted` / `readingB_refuted` / `readingC_proved` / `readingD_proved`。
証人の例として `factorization_example`（12 = 2·2·3）も証明した。

### #print axioms（実出力）

```text
'readingA_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'readingB_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'readingC_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'readingD_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

sorry：0個。非標準公理：なし（標準3公理のみ。古典論理は「素数かどうか」の場合分けで使用）。

### 前提・パラメータ

- 素数の定義＝定義A。定義域（0・1を含むか）と空積の規約は読みごとに明示した。

### 不足している定義

なし。規約の未指定が読みの分岐として現れたものである。

### 忠実性ノート

- 「素数の積」は重複を許し、個数を問わない読みを採用した。別の読みとして
  「相異なる素数の積」（4で偽）、「ちょうど2つの素数の積」（素数自身で偽）がありうるが、
  今回は形式化していない。
- 読みCの n=1 は空リストによるもので、空積=1という規約が仕事をしている。
  読みDにより、その規約依存は n=1 の一点に局在することが確認できる。
- 証明したのは存在のみで、一意性は主張に含まれないため扱っていない。

---

## 主張3：「ほとんどの自然数は合成数である」

「ほとんど」は勾配のある量化子なので、定義候補を複数挙げて読みごとに判定した。
合成数は `Composite n := ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n`（真の約数を持つ）と定義し、
0と1は素数でも合成数でもない。素数は定義A。

### 定義候補と状態ラベル

| 読み | 「ほとんど」の定義 | ラベル |
|---|---|---|
| A | 自然密度1（非合成数の個数が o(n)） | `DEBT`（文は形式化、解析的核が未証明） |
| B | 有限個の例外を除くすべて（cofinite） | `REFUTED`（Euclid：素数は無限に多い） |
| C | 十分大きな初期区間で合成数が多数派 | 読みAを前提として `PROVED`（単独では読みAの負債を継承） |

主たる読みとして採用したのはA（自然密度。数学における「ほとんど」の標準的な読み）。
BとCは対照として併記する。

### 形式化した文（読みA）

```lean
def countNonComp (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun m => !(compositeB m))).length

def DensityOne : Prop := ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * countNonComp n ≤ n
```

`compositeB` は合成数判定のBool版で、`compositeB_iff : compositeB n = true ↔ Composite n`
を証明済み。証人：`composite_four : Composite 4`、`¬ Composite 0/1/2/3`、
`countNonComp_ten : countNonComp 10 = 6`（0,1,2,3,5,7 の6個）。
検証済みの断片として `composite_of_even`（4以上の偶数は合成数）も証明した。

### 読みBの反証

`exists_prime_ge : ∀ N, ∃ q, PrimeA q ∧ N ≤ q`（Euclidの証明。K=1·2·…·N として
K+1 の素約数を取る）を証明し、`readingB_refuted : ¬ ∃ N, ∀ n, N ≤ n → Composite n`
を導いた。

### 読みCの条件付き証明

`majority_of_density : DensityOne → Majority` を sorry なしで証明した
（filter の分割に関する長さの補題＋読みAを k=3 で適用）。
読みC単独の真偽は読みAの負債に依存する。

### #print axioms（実出力）

```text
'readingB_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'readingA_density_debt' depends on axioms: [propext, sorryAx]
'majority_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'compositeB_iff' depends on axioms: [propext, Quot.sound]
```

実行時の警告（実出力）：`Claim3.lean:163:8: warning: declaration uses 'sorry'`

### sorryと負債

sorry：1個（`readingA_density_debt`）。
負っているもの：π(n) + 2 = o(n)、すなわち素数の自然密度が0であること。
初等的には「yより大きい素数は primorial と互いに素」から非合成数の密度
≤ ∏_{p≤y}(1−1/p) → 0 を示す道があるが、Mathlibなしの素のLeanでは
数え上げの補題群から構築する必要があり、未実施。文の形式化と、
読みCへの含意までは完了している。

### 前提・パラメータ

- 「ほとんど」の定義（A/B/C）。合成数の定義（真の約数の存在）。
- `countNonComp` は0と1を非合成数に数える（有限個の差であり密度には影響しないが明示する）。

### 不足している定義

なし。「ほとんど」は不足ではなく勾配のある語であり、候補の列挙と選択の明示で処理した。
自明化する定義（例：「ほとんど」を「4以上の偶数すべて」等に潰すこと）は入れていない。

### 忠実性ノート

- 合成数の定義として「素数でないこと」を採ると0と1が合成数になる。今回は真の約数による
  定義を採り、0と1をどちらでもないものとして扱った。密度の読みでは有限個の差として
  無影響だが、cofinite の読みでは分類が変わるため、選択を明示する。
- 読みAの文 `∀ k, ∃ N, ∀ n ≥ N, k * countNonComp n ≤ n` は
  「非合成数の自然密度が0」と同値な形を、実数・極限なしで書いたものである。
- 読みCは読みAより弱い主張であり、その含意自体は機械検証済み。
  したがって未解決部分は読みAの解析的核一点に局在している。
