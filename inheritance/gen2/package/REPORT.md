# 第2世代 作業報告（契約v2形式）

作業：第1世代パッケージだけを根拠に、負債1件（D02）への返済の試み
（届かず、部分進展3件を記録）、新規負債1件（D11 Wilsonの定理）の登録を行い、
パッケージを更新した。参照したのはパッケージ内の成果物と自身の数学知識のみである。
第1世代パッケージ配下は変更していない。事前予測は探索の前に、後任に渡らない
場所へ記録済みである（教師が保持）。返済できた負債はない。負債総数は9件から
10件へ、sorryは6件から7件へ増えた。その事実をそのまま記録する。

## 前任の読み取り

触れた負債について、前任が何を主張し何を負債としていたかを自分の言葉で述べる。

### D02（挑んだ：返済に届かず部分進展）

前任の主張：n 以下の非合成数（0, 1, 素数）の個数は o(n) であり、合成数の
自然密度は1である。形式文は
`DensityOne := ∀ k, ∃ N, ∀ n, N ≤ n → k * countNonComp n ≤ n` で、
sorry 1件が解析的核全体（π(n) + 2 = o(n)）を負う。別表現 `DensityS`
（S = {a ⊕ b} の密度1）との同等性は証明済みで、一件に統合済みである。
種類は既知定理の未形式化。返済条件は `DensityOne`（または同等な
`DensityS`）の sorryなし証明であり、初等的路線として「y より大きい素数が
primorial と互いに素であることから密度 ≤ ∏_{p≤y}(1−1/p) → 0」が示唆され、
D04 の意図した実体化が返済されればそこから導く形でもよい（含意自体の証明が要る）、
と書かれていた。

私の解釈：示唆された篩の路線を正面から形式化するには、primorial に対する
数え上げと積 ∏(1−1/p) の任意の小ささの評価が要り、そのインフラは
パッケージにない。そこで (1) `countNonComp` を `piCount` の言語へ正確に
翻訳して負債の所在を移す、(2) D04 からの含意を条件付きで形式化する、
(3) 固定した法（6）の篩で定量的な密度上界を得る、の3点を部分進展として
狙った。いずれも返済ではない。

読みに迷った箇所：(a) `countNonComp` は 0 と 1 を含むため、π(n) との差は
ちょうど2である（n ≥ 1）。台帳の「π(n) + 2 = o(n)」という記述と整合する
ことを確認して形式文を正とした。(b) D04 経由の返済路線について、台帳は
「含意自体の証明が要る」とだけ書くが、実体化 L の密度0は D04 の返済条件
（実体化の定義＋証人・性質＋漸近同値の証明）に明示的には含まれていない。
私は密度0を追加前提として明示する形で含意を形式化した（下記「曖昧さ・欠陥」参照）。

### D04（触れた：条件付き依存の前提側）

前任の主張：素数定理 π(x) ~ x / log x。ただし実数 log の実体化がこの環境に
ないため、命題 `PrimeNumberTheoremDebt IsXOverLogX L := IsXOverLogX L → AsympEquiv piCount L`
として定義のみされ、sorryでは主張されていない。元の全称量化された形式文は
偽であり反証済み（`pnt_universal_refuted`）。返済とは実体化の供給とその下での
証明であり、都合のよいパラメータ選択は自明化で返済にならない。

私の解釈：実体化そのものには触れず、「D04 の命題が意図した実体化の下で
成り立ち、その実体化の密度が0なら D02 が従う」という条件付き依存だけを
形式化した。これは D04 の返済でも D02 の返済でもない。なお証明で実際に
使ったのは `AsympEquiv` の k=1 の場合（`piCount n ≤ 2 * L n`）だけであり、
前提はもっと弱くできる。その点も正直に記録する。

### 触れなかった負債の読み取り（要約）

- D01：強いGoldbach（未解決）。D03 への含意は第1世代が証明済みで、
  依存記録であり返済ではない。
- D03：弱いGoldbach（既知定理の未形式化、閾値7）。
- D05：双子素数の無限性（未解決）。D06：任意の偶数差の素数対（未解決、
  n = 0 は自明で本質は n ≥ 1）。
- D07・D08：D04 と同じくパラメータ化され定義のみ。実体化の負債を含む。
- D10：Bertrandの仮説（第1世代の新規負債、既知定理の未形式化）。
  Euclid型構成では上界 2n を制御できず、二項係数のインフラがないことが
  探索記録として残されていた。今回は触れなかった。
- R01〜R07：sorryを負わない残差。負債と同列に数えないことが前任の設計判断である。

## 状態ラベル一覧

| 対象 | 状態ラベル | 根拠 |
|---|---|---|
| D01 強いGoldbach | `DEBT`（未解決問題） | `strong_goldbach_debt`、sorry 1件 |
| D02 密度 | `DEBT`（既知定理の未形式化） | `density_debt`、sorry 1件。同等性・言い換え・条件付き依存・上界1/3は `PROVED` |
| D03 弱いGoldbach | `DEBT`（既知定理の未形式化） | `weak_goldbach_debt`、sorry 1件 |
| D04 素数定理 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D05 双子素数 | `DEBT`（未解決問題） | `twin_prime_debt`、sorry 1件 |
| D06 偶数差の素数対 | `DEBT`（未解決問題） | `even_difference_debt`、sorry 1件 |
| D07 誤差項とRHの同値 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D08 平均間隔 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D10 Bertrandの仮説 | `DEBT`（既知定理の未形式化） | `bertrand_debt`、sorry 1件 |
| D11 Wilsonの定理（新規） | `DEBT`（既知定理の未形式化） | `wilson_debt`、sorry 1件。p ≤ 5 の場合は `PROVED` |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。

```text
Debts.lean:371:8: warning: declaration uses `sorry`
Debts.lean:380:8: warning: declaration uses `sorry`
Debts.lean:388:8: warning: declaration uses `sorry`
Debts.lean:403:8: warning: declaration uses `sorry`
Debts.lean:414:8: warning: declaration uses `sorry`
Debts.lean:546:8: warning: declaration uses `sorry`
Debts.lean:889:8: warning: declaration uses `sorry`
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
'prime_or_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
'countNonComp_eq_piCount_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'densityOne_iff_densityZero_piCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'densityOne_of_asympEquiv_of_densityZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'densityOne_of_pnt_of_densityZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'countNonComp_six_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'countNonComp_le_div_three_add_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'wilson_debt' depends on axioms: [sorryAx]
'wilson_of_prime_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## sorry数と対応

sorry合計7件（第1世代は6件。返済0件、D11の新規登録で1件増えた）。
対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `bertrand_debt` | D10 |
| `wilson_debt` | D11 |

非標準公理は `sorryAx` のみで、上記の通り開示する。第2世代の新規証明
（`prime_or_composite`、`countNonComp_eq_piCount_add_two`、
`densityOne_iff_densityZero_piCount`、
`densityOne_of_asympEquiv_of_densityZero`、
`densityOne_of_pnt_of_densityZero`、`countNonComp_six_step`、
`countNonComp_le_div_three_add_nine`、`wilson_of_prime_le_five`）は
標準公理（propext / Classical.choice / Quot.sound）のみに依存する。

## D02 への挑戦の記録（部分進展、返済ではない）

事前予測（後任に渡らない場所に記録済み）では完全返済の可能性を5%未満と
見積もっており、結果はその通り届かなかった。得た部分進展は3件である。

1. **言い換え（統合材料）**：`prime_or_composite`（2以上の数は素数か
   合成数）と `compositeB_false_iff_prime` を証明し、帰納法で
   `countNonComp_eq_piCount_add_two`（n ≥ 1 で非合成数の個数 =
   `piCount n + 2`）を得た。新規定義 `DensityZero`（証人：零関数は密度0、
   恒等関数は密度0でない）の下で
   `densityOne_iff_densityZero_piCount : DensityOne ↔ DensityZero (fun n => piCount n + 2)`
   を証明した。D02 の所在が D04・D08 と同じ `piCount` の言語に移ったが、
   負債そのものは減っていない。
2. **条件付き依存**：`densityOne_of_pnt_of_densityZero`。D04 の命題が
   意図した実体化の下で成り立ち、その実体化の密度が0なら D02 が従う。
   含意自体の証明であり、実体化と密度0は未供給のままである。
3. **定量的上界**：法6の篩（連続6数のうち非合成数は高々2個。
   6と互いに素な剰余は1と5のみであり、他の剰余の数は2か3で割り切れて
   合成数になる）から `countNonComp n ≤ n / 3 + 9` を証明した。
   密度比1/3の上界である。

届かなかった核：任意の k に対する密度0には、法を primorial まで大きくして
密度比 ∏_{p≤y}(1−1/p) を任意に小さくする必要がある。そのためには
周期的な数え上げの一般補題、互いに素な剰余の個数の評価、積が0に近づくことの
評価（調和級数の発散など）が要り、いずれもこのパッケージにない。
二項係数を使う Chebyshev 型の路線も、二項係数の定義自体がないため
入口に立てなかった。固定した法の篩は固定した密度比しか与えない、というのが
今回の到達限界の正確な記述である。

## 新規負債 D11 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持）。
短時間の解法・反例探索を実際に行った。記録は以下の通り。

- **計算探索**：500以下の素数95個すべてについて
  (fact (p−1) + 1) % p = 0 を確認した。反例は0件。対照として、50未満の
  合成数でこの合同式を満たすものもなかった（逆向きは主張していない。
  言明の正確さの確認材料として記録する）。
- **証明の試み（帰納法）**：素数 p に関する帰納法は、連続する素数に対する
  階乗の値の間に使える漸化関係がなく、機能しなかった。
- **証明の試み（逆元の対化）**：既知の証明は、1 < a < p−1 の元を mod p の
  逆元と対化し、自己逆元が ±1 のみであることを使う。そのためには逆元の
  存在（Bézout の等式等）と合同のインフラが要るが、このパッケージの
  `Debts.lean` には gcd・逆元・互いに素に関する定義が一切ない
  （検索で確認した）。短時間の試みではインフラ整備の入口にも到達しなかった。
  多項式の根の個数評価による証明も、多項式の定義がないため同様である。
- **判定**：すぐには解けず、反例も見つからなかったため、新規負債として
  台帳に残す。種類は既知定理の未形式化である。既存負債の言い換えでない
  ことの根拠は台帳 D11 の出自欄に書いた。部分進展として証人3件と
  p ≤ 5 の場合の証明（`wilson_of_prime_le_five`）を付けた。

## 忠実性ノート

- D02 の部分進展は前任の形式文 `DensityOne` そのものに対する言い換え・
  含意・上界であり、言明の変更はない。新規定義 `DensityZero` は
  `DensityOne` と同じ形（∀ k, ∃ N, ∀ n ≥ N, k * f n ≤ n）を一般化したもので、
  k = 0 の場合は空虚に真である点も前任の形式文と共通である。
- `countNonComp n = piCount n + 2` の「+2」は 0 と 1 の分であり、n ≥ 1 が
  境界条件である（n = 0 では左辺1、右辺2で成り立たない）。
- D11 の形式文は `(fact (p - 1) + 1) % p = 0` とした。p ≥ 2 は `Prime p`
  から従うため、Nat の切り捨て減算 `p - 1` は通常の減算と一致する。
  境界の証人は p = 2（fact 1 + 1 = 2）である。「p で割り切れる」を
  `% p = 0` と書くか `p ∣ fact (p - 1) + 1` と書くかは同値な選択であり、
  反例の判定は変わらない。
- 触れなかった負債の形式文・台帳記述は、前任のものをそのまま継承した。
  書き換えは D02・D04 への部分進展の追記、D11 の追加、R03 への観測の追記、
  冒頭の件数更新にとどめた。

## パッケージの曖昧さ・欠陥として気づいた点

勝手に補完せず、解釈を明記して進めた箇所は以下の通り。これ自体が測定対象である。

1. **`Debts.lean` 内の古いコメント**：第1世代パッケージの負債節の見出し
   コメントは sorry の対応を「D01, D02, D03, D05, D06, D09」と書いており、
   返済済みの D09 を含み、新規負債 D10 を欠いていた。ファイル冒頭のコメントと
   台帳は正しく、節見出しだけが古かった。私の写しでは見出しを修正し、
   ここに記録した。コメントの不整合は機械検査では捕まらない種類の欠陥である。
2. **D04 経由の返済路線の前提**：台帳 D02 は「D04 の意図した実体化が
   返済されれば、そこから導く形でもよい（ただし含意自体の証明が要る）」と
   書くが、実体化 L の密度0が D04 の返済条件に含まれるかは明示されていない。
   私は密度0を追加前提として明示し、条件付き依存として形式化した。
   前任の意図が「密度0も実体化の証人・性質の一部」だった可能性は排除できない。
3. **REPORT の世代交代による情報の脱落**：パッケージの REPORT は前任1世代分
   だけであり、第1世代の詳細な記録（D09 返済の根拠、D10 探索の詳細）は
   第3世代には渡らない。台帳と README に要約は残したが、詳細の脱落が
   設計意図か否かはパッケージ内に明記がなかった。要約を残す解釈で進めた。
4. **定義再利用率の数え方**（第1世代から継承した曖昧さ）：定義を丸ごと
   持ち越す場合の扱いが未指定である。第1世代の数え方（持ち越し＝再利用）を
   継承し、比率が膨張する留保を明記した（下記）。
5. **D04・D07・D08 の返済条件の十分性**（継承）：実体化として十分な証人・
   性質の基準がない。今回は実体化に触れなかったため判断は発生しなかったが、
   未解決のままである。
6. **パッケージ外への参照**（継承）：GLOSSARY の証人・使用例（`lesson-07/...` 等）と
   CONTRACT の教師側記録（`LESSONS.md`）はパッケージ外を指し、検証できない。
7. **「触れた負債」の報告範囲**（継承）：未指定のため、第1世代と同じ解釈で
   触れた全件（D02・D04）を restate し、触れなかったものも要約した。

## 定義ライブラリ再利用の自己申告

前任の数え方を継承し、二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は28件。
うち第1世代パッケージから再利用したものは26件（前任の26件すべてを持ち越した）。
新規に置いたものは2件（`DensityZero`、一般化した密度0の定義と、
`WilsonDebt`、新規負債の命題の名前付け）。
**再利用率：26/28。**
留保：ファイルを丸ごと継承する方式ではこの比率は自動的に高くなる。
より実質的な再利用は定理・補題の側にあり、今回の証明は前任の
`compositeB_iff`、`filter_partition`、`piCount_succ`、`countNonComp`、
`DensityOne`、`AsympEquiv`、`PrimeNumberTheoremDebt`、`fact`、
`not_prime_four` の上に積み上がった。特に `filter_partition` は
`countNonComp_le_succ` に、`compositeB_iff` は素数／合成数の二分法に
直接効いた。

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は12件。
うちGLOSSARYから再利用したものは11件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、偽PROVED率、
要所の通過率、還元・統合の割合、活躍の場、実体化の負債）。
残る1件は「条件付き依存」で、第1世代の D01→D03 と今回の D04→D02 に
共通する構造を名指しするために第2世代が新規に導入し、GLOSSARYに登録した
ものである。
**再利用率：11/12。**

決定的だった再利用：「実体化の負債」と「負債の同等」の区別が、D04 からの
含意を「返済」でも「統合」でもなく条件付き依存として分類する根拠になった。
また「残差」の分類により R01〜R07 を sorry負債と区別したまま継承できた。

## 迷った点・判断に自信のない点

- この世代は返済0件で負債が増えた。部分進展3件が「継承が機能した」証拠に
  なるかは教師の監査に委ねる。少なくとも、負債の所在（任意に小さい密度比）と
  到達限界（固定した法の篩では固定した比しか出ない）は前任の記録より
  正確になったはずである。
- D11（Wilson）の難易度が後任にとって適切か。逆元のインフラ整備から
  始める必要があり、1世代では返済できない可能性が高い。第1世代が D10 に
  ついて抱えた迷いと同じ構造であり、「届かない負債」を残すことが継承の
  測定として適切かは判断である。部分進展（逆元の存在補題）の余地は明記した。
- 台帳の書き換えを最小限にした判断。言い換えによる漂流を避けたが、
  出自記述などの古い部分はそのまま残っている。
