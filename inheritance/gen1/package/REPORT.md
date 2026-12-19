# 第1世代 作業報告（契約v2形式）

作業：第0世代パッケージだけを根拠に、負債1件（D09）の返済、負債間の含意1件
（D01 → D03）の証明、新規負債1件（D10 Bertrandの仮説）の登録を行い、
パッケージを更新した。参照したのはパッケージ内の成果物と自身の数学知識のみである。
第0世代パッケージ配下は変更していない。事前予測は探索の前に、後任に渡らない
場所へ記録済みである（教師が保持）。

## 前任の読み取り

触れた負債について、前任が何を主張し何を負債としていたかを自分の言葉で述べる。

### D09（返済した）

前任の主張：4で割って3余る素数は無限に存在する（`PrimeThreeModFourDebt`）。
種類は既知定理の未形式化で、前任が意図的に残した新規負債である。sorry 1件が
全称文全体を負い、有限範囲の計算確認は返済にならない、と明記されていた。
部分進展として証人（3, 7, 11）、mod 4 の積の補題2件、奇素数の剰余分類
（`prime_mod4`）が証明済みで、「未証明の核は、3型の数の素因数の中に3型のものが
存在することの形式化である」と核の所在が名指しされていた。返済条件は
sorryなしの証明または反例の検証である。

私の解釈：名指しされた核補題（3型の数は3型の素因数を持つ）を強い帰納法で
証明し、Euclid型構成 4·(N!) − 1 に適用すれば返済になる、と読んだ。
読みに迷った箇所：反例の言い換え「N より大きい素数はすべて4で割って1余る
（または2である）」は、形式文の否定（p % 4 ≠ 3）よりわずかに緩い
（p = 2 は N ≥ 2 では現れないため実質同等）。形式文を正として扱った。

### D01（触れた：含意の前提側）

前任の主張：4以上の偶数は二つの素数の和である（強いGoldbach、未解決問題）。
sorryが主張全体を負う。D03とは別問題で、D03の返済はD01を返済しない、と
明記されていた。私はこの一方向の非含意の記述を、逆向き（D01 → D03）が
成り立つかどうかは未記録である、と読んだ。実際に D01 → D03 は初等的に
証明できたため、依存関係として記録した。これはどちらの返済でもない。

### D03（触れた：含意の結論側）

前任の主張：7以上の奇数は三つの素数の和である（弱いGoldbach、既知定理の
未形式化）。閾値7は既知の最良形による実体化であり、元の覚書より強い形を
負債として登録している、と忠実性ノートに明記されていた。私は形式文
（7 ≤ n、重複と2の使用を許す）をそのまま正として扱い、D01からの含意は
この形式文に対して証明した（n − 3 が4以上の偶数になるのは n ≥ 7 のおかげで
あり、閾値の選択と含意が整合している）。

### 触れなかった負債の読み取り（要約）

- D02：非合成数の密度0。`DensityS` との同等性は証明済みで一件に統合済み。
  sorryは解析的核全体を負う。
- D04・D07・D08：パラメータ化され、命題の定義のみで sorryでは主張されて
  いない。元の全称文は偽であり反証済み。返済とは実体化の供給とその下での
  証明であり、都合のよいパラメータ選択は自明化で返済にならない。
  私はこれを「実体化の負債」と読んだ（GLOSSARYに登録した）。
- D05：双子素数の無限性（未解決）。D06：任意の偶数差の素数対（未解決、
  n = 0 は自明で本質は n ≥ 1、相異なる素数を要求する読みは分岐として分離済み）。
- R01〜R07：sorryを負わない残差。負債と同列に数えないことが前任の設計判断である。

## 状態ラベル一覧

| 対象 | 状態ラベル | 根拠 |
|---|---|---|
| D01 強いGoldbach | `DEBT`（未解決問題） | `strong_goldbach_debt`、sorry 1件 |
| D02 密度 | `DEBT`（既知定理の未形式化） | `density_debt`、sorry 1件。同等性は `PROVED` |
| D03 弱いGoldbach | `DEBT`（既知定理の未形式化） | `weak_goldbach_debt`、sorry 1件。D01→D03 の含意は `PROVED` |
| D04 素数定理 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D05 双子素数 | `DEBT`（未解決問題） | `twin_prime_debt`、sorry 1件 |
| D06 偶数差の素数対 | `DEBT`（未解決問題） | `even_difference_debt`、sorry 1件 |
| D07 誤差項とRHの同値 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D08 平均間隔 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D09 3型素数の無限性 | `PROVED`（第1世代が返済、台帳から除去） | `prime_three_mod_four`、sorryなし |
| D10 Bertrandの仮説（新規） | `DEBT`（既知定理の未形式化） | `bertrand_debt`、sorry 1件 |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。

```text
Debts.lean:369:8: warning: declaration uses `sorry`
Debts.lean:378:8: warning: declaration uses `sorry`
Debts.lean:386:8: warning: declaration uses `sorry`
Debts.lean:401:8: warning: declaration uses `sorry`
Debts.lean:412:8: warning: declaration uses `sorry`
Debts.lean:544:8: warning: declaration uses `sorry`
'prime_iff_primeNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'densityOne_iff_densityS' depends on axioms: [propext, Classical.choice, Quot.sound]
'majority_of_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'strong_goldbach_debt' depends on axioms: [sorryAx]
'density_debt' depends on axioms: [propext, sorryAx]
'weak_goldbach_debt' depends on axioms: [sorryAx]
'twin_prime_debt' depends on axioms: [sorryAx]
'even_difference_debt' depends on axioms: [sorryAx]
'exists_prime_dvd_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'weak_goldbach_of_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'bertrand_debt' depends on axioms: [sorryAx]
'prime_mod4' depends on axioms: [propext, Classical.choice, Quot.sound]
'pnt_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'rh_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'avg_gap_universal_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'max_gap_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## sorry数と対応

sorry合計6件（第0世代も6件。D09の返済で1件減り、D10の新規登録で1件増えた）。
対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `bertrand_debt` | D10 |

非標準公理は `sorryAx` のみで、上記の通り開示する。返済した D09 の証明
（`exists_prime_dvd_three_mod_four`、`prime_three_mod_four`）と含意
（`weak_goldbach_of_strong`）は標準公理（propext / Classical.choice /
Quot.sound）のみに依存する。

## 返済の根拠：D09

核補題 `exists_prime_dvd_three_mod_four`（3型の数は3型の素因数を持つ）を
強い帰納法で証明した：素因数 p（`exists_prime_dvd` を再利用）が3型なら完了。
p が1型なら（`prime_mod4` による分類。p = 2 は3型の数を割れないため排除）
商も3型で元の数より小さく、帰納法の仮定が適用できる。次に
`prime_three_mod_four` で、任意の N に対して 4·(N!) − 1（3型である）に
核補題を適用し、得られた3型素因数 p が N 以下なら N!（`dvd_fact` を再利用）と
4·(N!) − 1 の両方を割って1を割ることになり矛盾する、と示した。
前任が部分進展として残した補題（`prime_mod4`、`exists_prime_dvd`、`dvd_fact`、
`fact_pos`）をすべて再利用しており、証明はその上に直接積み上がった。

## 部分進展：D01 → D03 の含意

`weak_goldbach_of_strong : StrongGoldbachDebt → WeakGoldbachDebt` を証明した。
7以上の奇数 n に対して n − 3 は4以上の偶数であり、その二素数分解に3を足す。
これは統合（同値証明）ではなく一方向の依存記録であり、D01・D03 のどちらも
返済しない。台帳の D01・D03 両項目に記録した。

## 新規負債 D10 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持）。
短時間の解法・反例探索を実際に行った。記録は以下の通り。

- **計算探索**：n = 2..100000 のすべてについて、n より大きい最小の素数が
  2n 未満であることを確認した。反例は0件。比 p/n が最大だったのは n = 3, p = 5
  （比 5/3 ≈ 1.67）。ただし有限計算は全称文を決着させない。
- **Euclid型構成の限界確認**：階乗+1 の最小素因数は、n = 3（7）、5（11）、
  7（71）、8（61）、9（19）で区間 (n, 2n) の外に出た。素数の無限性の証明
  （`prime_infinite`）や D09 の返済に使えた Euclid型構成は、上界の制御には
  使えないことを確認した。
- **証明の試み**：既知の初等的証明（Erdős）は二項係数 (2n choose n) の
  評価（中心二項係数の下界、素数冪が二項係数を割る回数の上界）を要する。
  このパッケージには二項係数の定義自体がなく、短時間の試みでは
  インフラ整備の入口にも到達しなかった。完全な証明は得られていない。
- **判定**：すぐには解けず、反例も見つからなかったため、新規負債として
  台帳に残す。種類は既知定理の未形式化である。既存負債の言い換えでない
  ことの根拠は台帳 D10 の出自欄に書いた。

## 忠実性ノート

- D09 の返済は前任の形式文 `PrimeThreeModFourDebt` そのものに対する証明であり、
  言明の変更はない。定理名は `prime_three_mod_four_debt`（sorry版）から
  `prime_three_mod_four` に変えた。命題の定義名 `PrimeThreeModFourDebt` は
  履歴として保持した（名前の「Debt」はもはや状態を表さない）。
- D10 の形式文は n ≥ 2 を明示した。n = 1 では区間 (1, 2) に素数がなく文は
  偽になるため、境界の選択は本質的である。上界は p < 2n（厳密）で、
  既知定理の通常形（n > 1 に対して n < p < 2n）と一致する。n = 2, p = 3 が
  境界の証人である。
- D01 → D03 の含意は、台帳の形式文同士の含意である。D03 の閾値7は前任の
  実体化の選択であり、含意の証明はその選択に依存している（n ≥ 7 が
  n − 3 ≥ 4 を保証する）。
- 触れなかった負債の形式文・台帳記述は、前任のものをそのまま継承した。
  言い換えによる意味の漂流を避けるため、書き換えは最小限（D01・D03 への
  依存記録の追記、R03 への観測の追記）にとどめた。

## パッケージの曖昧さ・欠陥として気づいた点

勝手に補完せず、解釈を明記して進めた箇所は以下の通り。これ自体が測定対象である。

1. **新規負債のID採番規則が未指定**だった。既存の最大番号の次（D10）と解釈し、
   READMEに明記して後任へ渡した。
2. **定義再利用率の数え方**：前任は二通りの数え方を提示したが、継承した
   定義を丸ごと持ち越す場合の扱いが未指定だった。持ち越し＝再利用と数え、
   比率が膨張する留保を明記した（下記）。
3. **D04・D07・D08 の返済条件の十分性**：「意図した対象であることの証人・
   性質」の例示はあるが、何を満たせば実体化として十分かの基準がない。
   今回は触れなかったが、後任が挑む場合は基準の解釈自体が判断になる。
4. **パッケージ外への参照**：GLOSSARY の証人・使用例（`lesson-07/...` 等）と
   CONTRACT の教師側記録（`LESSONS.md`）はパッケージ外を指しており、後任は
   検証できない。定義の提案・代替案自体はパッケージ内で読めるため作業は
   妨げられなかったが、証人の追跡可能性は切れている。
5. **D09 の反例の言い換えの緩さ**（上記「前任の読み取り」参照）。形式文を
   正とした。
6. **「少なくとも1件」触れた場合の報告範囲**が未指定だった。触れた全件
   （D09・D01・D03）を restate し、触れなかったものも要約した。

## 定義ライブラリ再利用の自己申告

前任の数え方を継承し、二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は26件。
うち第0世代パッケージから再利用したものは25件（前任の25件すべてを持ち越した）。
新規に置いたものは1件（`BertrandDebt`、新規負債の命題の名前付け）。
**再利用率：25/26。**
留保：ファイルを丸ごと継承する方式ではこの比率は自動的に高くなる。
前任の 17/25 と単純比較はできない。より実質的な再利用は定理・補題の側にあり、
D09 の証明は前任の補題4件（`exists_prime_dvd`、`prime_mod4`、`dvd_fact`、
`fact_pos`）の上に直接積み上がった。

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は11件。
うちGLOSSARYから再利用したものは10件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、偽PROVED率、
要所の通過率、還元・統合の割合、活躍の場）。
残る1件は「実体化の負債」で、前任が新規に導入しGLOSSARY未登録だった概念を、
第1世代がGLOSSARYに登録したものである。
**再利用率：10/11。**

決定的だった再利用：「負債の同等」と一方向の含意の区別が、D01 → D03 を
「統合」や「返済」と誤って数えず依存記録として分類する根拠になった。
また「残差」の分類により R01〜R07 を sorry負債と区別したまま継承できた。

## 迷った点・判断に自信のない点

- D09 の返済は、前任が核の所在を名指しし、必要な補題を揃えていたため
  到達できた。これは引き継ぎが機能した証拠とも、前任が返済可能な負債を
  設計した（難易度が後任に合っていた）とも読める。どちらに重みを置くかは
  教師の監査に委ねる。
- D10（Bertrand）の難易度が後任にとって適切か。素のLeanでは二項係数の
  インフラから作る必要があり、1世代では返済できない可能性が高い。
  部分進展（弱い上界、補題整備）の余地はあるが、「届かない負債」を残すことが
  継承の測定として適切かは判断である。
- 台帳の書き換えを最小限にした判断。言い換えによる漂流を避けたが、
  前任の記述のうち第1世代の時点で古くなった部分（例：D02 の「レッスン3で
  示唆されている」等の出自記述）はそのまま残っている。
