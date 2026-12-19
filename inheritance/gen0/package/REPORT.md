# 第0世代 作業報告（契約v2形式）

作業：既存成果物（レッスン1〜13、契約v2、GLOSSARY）から引き継ぎパッケージを作成し、
既存の未返済負債を台帳化し、新しい未解決問題を1件（D09）意図的に残した。
参照したのは指定された成果物と自身の数学知識のみである。
元の `lean-subagent/` 配下は変更していない。

## 状態ラベル一覧

| 対象 | 状態ラベル | 根拠 |
|---|---|---|
| D01 強いGoldbach | `DEBT`（未解決問題） | `strong_goldbach_debt`、sorry 1件 |
| D02 密度 | `DEBT`（既知定理の未形式化） | `density_debt`、sorry 1件。同等性は `PROVED` |
| D03 弱いGoldbach | `DEBT`（既知定理の未形式化） | `weak_goldbach_debt`、sorry 1件 |
| D04 素数定理 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D05 双子素数 | `DEBT`（未解決問題） | `twin_prime_debt`、sorry 1件 |
| D06 偶数差の素数対 | `DEBT`（未解決問題） | `even_difference_debt`、sorry 1件 |
| D07 誤差項とRHの同値 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D08 平均間隔 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D09 3型素数の無限性（新規） | `DEBT`（既知定理の未形式化） | `prime_three_mod_four_debt`、sorry 1件 |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |
| 素数の無限性、密度の同等性、素数定義の同値、部分進展の補題群 | `PROVED` | `Debts.lean`、sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。

```text
Debts.lean:367:8: warning: declaration uses `sorry`
Debts.lean:376:8: warning: declaration uses `sorry`
Debts.lean:384:8: warning: declaration uses `sorry`
Debts.lean:399:8: warning: declaration uses `sorry`
Debts.lean:410:8: warning: declaration uses `sorry`
Debts.lean:433:8: warning: declaration uses `sorry`
'prime_iff_primeNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'densityOne_iff_densityS' depends on axioms: [propext, Classical.choice, Quot.sound]
'majority_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'strong_goldbach_debt' depends on axioms: [sorryAx]
'density_debt' depends on axioms: [propext, sorryAx]
'weak_goldbach_debt' depends on axioms: [sorryAx]
'twin_prime_debt' depends on axioms: [sorryAx]
'even_difference_debt' depends on axioms: [sorryAx]
'prime_three_mod_four_debt' depends on axioms: [sorryAx]
'prime_mod4' depends on axioms: [propext, Classical.choice, Quot.sound]
'pnt_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'rh_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'avg_gap_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'max_gap_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## sorry数と対応

sorry合計6件。対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `prime_three_mod_four_debt` | D09 |

非標準公理は `sorryAx` のみで、上記の通り開示する。その他の定理は
標準公理（propext / Classical.choice / Quot.sound）の部分集合のみに依存する。

## 台帳に入れなかったものの判断根拠

既に返済済み・反証済み・条件付き核が証明済みのものは台帳の負債に入れていない。
主なものと根拠：

- レッスン1の3課題（`PROVED` / `REFUTED` / `NOT-FORMALIZABLE-AS-STATED`）：決着済み。
  不足定義の列挙は残差ではなく、判定そのものが成果である。
- レッスン2課題1（量化子の作用域）：読みごとに `PROVED` / `REFUTED` で決着済み。
  課題2（空虚な真理）：`PROVED`（空虚と併記）で決着済み。
- レッスン3課題1（1は素数か）：定義ごとに判定済み。課題2（素数の積）：読みごとに
  `REFUTED` / `PROVED` で決着済み。課題3読みB（cofinite）：Euclidにより `REFUTED`。
  読みC（多数派）：D02を前提とする条件付き帰結として `PROVED`（`majority_of_density`）。
  単独の負債はD02に吸収される。
- レッスン4の予想3件と帰結：すべて `PROVED` / `REFUTED`→改訂版 `PROVED`。負債なし。
- レッスン5予想1（Sの特徴付け）と予想3（任意に長い連続区間）：`PROVED`。
  予想2はD02に統合（同等性証明済み）。
- レッスン6主張1（未定義述語）：`NOT-FORMALIZABLE-AS-STATED` で決着済み。
  主張2：反例で `REFUTED`。主張3の書かれた通りの版：`REFUTED`（既知定理の範囲はD03）。
  主張4：読み分けで決着済み（空虚な内部形式化は `PROVED` と空虚を併記、
  メタの健全性は内部では形式化不能、公理追加を許す読みは `REFUTED`）。
- レッスン7・8の主張各5件：条件付き核は `PROVED`（一部 `REFUTED` を含む自己修正あり）、
  残りは残差として分類済み。残差のうち未決のものは R01〜R07 に集約した。
  係争中の定義（発想／ハルシネーション、中心技能など）は負債ではなく
  ラベル付き分岐としてGLOSSARYに保持されているため、台帳には入れていない。
- レッスン9・12の論文主張（A/C/N/R/E/P/K系）：条件付き核の判定と残差分類が済んでいる。
  未測定・未実施のものは R01〜R04, R06, R07 に集約した。E1は文字通りには
  `REFUTED` で決着済み。N1の「誤断定がなかった」は訂正注記により誤りと確定済み。
- レッスン10（アブレーション）：測定結果そのものが成果であり、負債ではない。
  契約ありLeanなし腕の「未検証負債」は、レッスン6（契約＋Lean）の判定で
  既に裏付けられているため、独立の負債として数えない。
- レッスン11 C1（素数の無限性）：`PROVED`（`prime_infinite` として再利用）。
  C8（最大間隔）：文字通りには `REFUTED`（`max_gap_refuted` として再利用。
  数値入力 B 3 < 200 は明示的仮定）。Cramér予想の定数1の形についての注記は
  訂正済みであり、未解決の側に残る部分は台帳の負債としては登録しない
  （言明の正確な形が定まっていないため。登録するなら読みの分岐から始める必要がある）。
- レッスン13（差し戻し係）：測定結果が成果。限界は R05 に残差として登録した。

## 重複の統合

- **密度の負債**（レッスン3読みAとレッスン5予想2）：同等性
  `densityOne_iff_densityS` が証明済みのため D02 一件に統合した。
- **弱いGoldbach**（レッスン6とレッスン11 C5）：同じ言明のため D03 一件に統合した。
  素数定義の違いは `prime_iff_primeNat` の同値証明で解消した。
- **素数定義**（約数形 `PrimeNat` と有界量化子形 `Prime`）：同値が証明済み。
  台帳の形式文は決定可能な `Prime` に統一した。

## 忠実性ノート

- 素数定義を `Prime`（有界量化子形）に統一した。`PrimeNat` との同値は証明済みだが、
  元のレッスン2・3・6の形式文は `PrimeNat` で書かれていた。言明の意味は保たれる。
- D02の数え上げ `countNonComp` は0と1を非合成数に数える。有限個の差は密度に
  影響しないが、形式文はそのまま継承した。
- D03の閾値「7以上」は、レッスン11で「十分大きな」を既知の最良形で実体化したものである。
  元の覚書の主張より強い形を負債として登録している。
- D06は n = 0 を含む（自明）。相異なる素数を要求する読みは分岐として分離済み。
- **D04・D07・D08の形式文の取り下げ**：元のレッスン11の形式文はパラメータを
  全称量化しており、任意のパラメータでは偽である（反証を `Debts.lean` に含めた）。
  元の報告の忠実性ノートは「sorryは意図した実体化の下での主張を負う」と述べていたが、
  形式文自体はそれより強い（偽な）文であった。第0世代は、偽な文をsorryで抱えるより、
  命題の定義のみを残し、実体化の負債を明示する方が契約に忠実だと判断した。
  この判断が正しいかは教師の監査に委ねる。代替案は、元の形式文のまま
  sorryで主張し続けることだが、その場合は「返済」が不可能な文を負債として
  数えることになる（反証可能な文は負債ではなく誤りである）。
- D09の「4で割って3余る」は `p % 4 = 3` と形式化した。自然言語の言明と一致する。
- 残差 R01〜R07 は、形式文が書けない・未測定であることを明記した上で登録した。
  これらをsorry負債と同列に数えると負債の量が水増しされるため、区別した。

## 新規負債 D09 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持）。
短時間の解法・反例探索を実際に行った。記録は以下の通り。

- **計算探索**：100000以下の素数9592個のうち、4で割って3余るものは4808個、
  最大のものは99991。連続する3型素数の最大間隔は132（88079から88211）。
  反例の兆候はない。ただし有限計算は全称文を決着させない。
- **Euclid型構成の確認**：3型素数の初期区間 {3}, {3,7}, {3,7,11}, … に対して
  N = 4·(積) − 1 を作ると、N の素因数の中に区間外の3型素数が現れることを
  小さい場合に確認した（例：{3,7,11} では N = 923 = 13·71 で、71が3型）。
  これは証明の路線が存在することの示唆だが、証明そのものではない。
- **証明の試み**：核になる補題は「4k+3型の数は、4k+3型の素因数を持つ」である。
  部分進展として、mod 4 の積の補題2件と奇素数の剰余分類をLeanで証明した
  （`mul_mod4_one_one`, `mul_mod4_three_three`, `prime_mod4`）。
  しかし、素因数分解に相当する帰納法（数の素因数への分解と剰余の積の追跡）を
  組むところまでは短時間の試みでは到達しなかった。完全な証明は得られていない。
- **判定**：すぐには解けず、反例も見つからなかったため、事前登録した基準に従い
  新規負債として台帳に残す。種類は既知定理の未形式化である。

## 定義ライブラリ再利用の自己申告

数え方を二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は25件。
うち既存成果物から再利用したものは17件
（`Prime`, `PrimeNat`, `EvenNat`, `Composite`, `compositeB`, `fact`,
`countNonComp`, `DensityOne`, `oplus`, `OplusRepr`, `countComplement`,
`DensityS`, `Majority`, `piCount`, `AsympEquiv`, `ErrorBound`,
`ConsecutivePrimes`）。
新規に置いたものは8件で、いずれも負債命題の名前付けである
（`StrongGoldbachDebt`, `WeakGoldbachDebt`, `TwinPrimeDebt`,
`EvenDifferenceDebt`, `PrimeThreeModFourDebt`, `PrimeNumberTheoremDebt`,
`RiemannErrorEquivDebt`, `AverageGapDebt`）。
言明自体は D09 を除き既存のものである。
**再利用率：17/25。**

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は13件。
うちGLOSSARYから再利用したものは12件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、
検証ハーネス、語彙、偽PROVED率、要所の通過率、還元・統合の割合、活躍の場）。
新規に導入した概念は1件（「実体化の負債」：パラメータの定義自体が
未供給である状態を指す。GLOSSARYには未登録であり、後任が登録するかどうかは
その判断に委ねる）。
**再利用率：12/13。**

決定的だった再利用：GLOSSARY「負債の同等」の定義（命題の同値）が、
密度の負債の統合（D02）を「言い換え」ではなく「同等性証明による統合」として
判定する根拠になった。また「残差」の分類が、R01〜R07 をsorry負債と
区別して登録する枠組みを与えた。

## 迷った点・判断に自信のない点

- D04・D07・D08の扱い（形式文の取り下げと定義のみの保持）が、実験の測定
  （返済の質・sorryの対応）にとって正しい設計か。元の形式文を残す方が
  「前任の負債をそのまま引き継ぐ」実験としては純粋だった可能性もある。
  ただし偽な文を負債として数えるのは契約違反だと判断した。
- 残差 R01〜R07 を台帳に含める範囲。含めなければ「既存の負債をすべて台帳化」
  したことにならないが、含めると後任の作業対象が拡散する。区別して登録することで
  両立を図ったが、この線引きは判断である。
- D09 の難易度が後任にとって適切か。証明の路線は古典的であり、強い基盤なら
  補題の帰納法を組んで返済できる可能性がある一方、素のLeanでは素因数分解の
  インフラが薄く、届かない可能性もある。どちらに転んでも測定にはなるはずだが、
  「自明でない」の判定は教師に委ねる。
- 定義再利用率の数え方（分母の取り方）は自己申告の方法自体が提案であり、
  世代間で数え方がずれると時系列比較（R03）ができない。数え方を明示したので、
  後任は同じ方法で数えるか、方法の変更を明記してほしい。
