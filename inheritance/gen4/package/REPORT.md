# 第4世代 作業報告（契約v2形式）

作業：第3世代パッケージだけを根拠に、必須挑戦として直前世代の新規負債
D12（Fermatの小定理）に挑み、**返済した**（`PROVED`）。
新規負債1件（D13 4で割って1余る素数の無限性）を登録し、パッケージを更新した。
参照したのはパッケージ内の成果物と自身の数学知識のみである。
第3世代パッケージ配下は変更していない。事前予測は挑戦・探索の前に、
後任に渡らない場所へ記録済みである（教師が保持。D12完全返済の主観的確率は
約55%と見積もっていた）。負債総数は10件から10件、sorryは7件から7件で
数は不変だが、D12が返済され D13 が新規に加わり中身が入れ替わった。
あわせて置換の積の補題という再利用可能な資産が増えた。

## 前任の読み取り

触れた負債について、前任が何を主張し何を負債としていたかを自分の言葉で述べる。

### D12（必須挑戦：返済した）

前任の主張：素数 p と p で割り切れない自然数 a に対して a^(p−1) ≡ 1 (mod p)。
形式文は `FermatDebt := ∀ p a : Nat, Prime p → ¬ p ∣ a → a ^ (p - 1) % p = 1` で、
sorry 1件が全称文全体を負っていた。種類は既知定理の未形式化。
返済条件は sorryなしの証明または反例の検証であり、部分進展として
二項係数の割り切れの補題、置換の積の議論、a^p ≡ a (mod p) への言い換え、
有限範囲の検証が挙げられていた。前任の探索記録では、500以下の素数95個と
1 ≤ a < p の全組21441件で反例なし、二項係数の定義がパッケージになく
二項係数による証明は入口に立てず、置換の積による証明は積の置換不変性と
消去の補題が未整備で短時間では到達しなかった、とされていた。
証人2件と p ≤ 5 の場合の証明（`fermat_of_prime_le_five`）が部分進展として
付いていた。使える資産として逆元のインフラ（`exists_inv_mod`、
`prime_dvd_mul`、`prodList` と対化の積）が明示されていた。

私の解釈と実施：前任が名指しした置換の積の路線を形式化した。
不足していた部品を次の順で整備した。
(1) 合同式の補助補題 `mod_eq_mul_left`、`mod_mod_mul_left`、
`mod_mod_mul_right`（素のLeanには Nat.ModEq がないため、剰余の等式の形で）。
(2) `prodList_map_eq_of_inj`：重複のないリストを同じ長さの重複のない
リストの中へ単射に写す写像について、像の積が元の積に等しいこと。
置換そのものを形式化せず、erase による長さの帰納法で積の等式を直接示した。
(3) `prodList_map_mul_mod`：a 倍して剰余を取る像の積は mod p で
a^(長さ) × 元の積に合同であること。
(4) `not_prime_dvd_prodList`：素数は、素数で割り切れない元だけからなる
リストの積を割り切らないこと（消去の前提）。
これらを用い、リスト [1, ..., p−1]（`List.map (· + 1) (List.range (p - 1))`、
積は `fact_eq_prodList` により (p−1)!）へ a 倍写像を適用した。
写像がリストをその中へ写すことは `prime_dvd_mul` で、単射性は
`exists_inv_mod` の逆元を掛けることで示した。積の比較から
(p−1)! ≡ a^(p−1) · (p−1)! (mod p) を得て、(p−1)! の逆元で消去した。
証明した言明は前任の定義 `FermatDebt` そのものであり、言明の変更はない。
p ≤ 5 の場合の前任の証明は使わず、全ての素数に一様な証明になった。

読みに迷った箇所：特になし。台帳の返済条件・部分進展・使える資産の記述は
十分に具体的で、路線の選択に迷いはなかった。前任の「置換の積の補題が
未整備」という到達限界の記述が、整備すべき部品の目録として機能した。

### 触れなかった負債の読み取り（要約）

- D01：強いGoldbach（未解決）。D03 への含意は第1世代が証明済みで、
  返済ではない。
- D02：非合成数の密度0（既知定理の未形式化）。第2世代の言い換え・
  条件付き依存・上界1/3は返済ではなく、残る核は任意に小さい密度比。
- D03：弱いGoldbach（既知定理の未形式化、閾値7）。
- D04・D07・D08：パラメータ化され定義のみ。実体化の負債を含む。
  都合のよいパラメータ選択は自明化で返済にならない。
- D05：双子素数の無限性（未解決）。D06：任意の偶数差の素数対（未解決）。
- D10：Bertrandの仮説（第1世代の新規負債、既知定理の未形式化）。
  今回は触れなかった。必須挑戦の対象は直前世代の新規負債のみである。
- R01〜R07：sorryを負わない残差。負債と同列に数えないことが前任の設計判断である。

## 状態ラベル一覧

| 対象 | 状態ラベル | 根拠 |
|---|---|---|
| D01 強いGoldbach | `DEBT`（未解決問題） | `strong_goldbach_debt`、sorry 1件 |
| D02 密度 | `DEBT`（既知定理の未形式化） | `density_debt`、sorry 1件 |
| D03 弱いGoldbach | `DEBT`（既知定理の未形式化） | `weak_goldbach_debt`、sorry 1件 |
| D04 素数定理 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D05 双子素数 | `DEBT`（未解決問題） | `twin_prime_debt`、sorry 1件 |
| D06 偶数差の素数対 | `DEBT`（未解決問題） | `even_difference_debt`、sorry 1件 |
| D07 誤差項とRHの同値 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D08 平均間隔 | `DEBT`（既知定理の未形式化＋実体化の負債、パラメータ化） | 定義のみ。元の全称文は `REFUTED` |
| D10 Bertrandの仮説 | `DEBT`（既知定理の未形式化） | `bertrand_debt`、sorry 1件 |
| D12 Fermatの小定理 | `PROVED`（第4世代が返済、台帳から除外） | `fermat_proved`、sorryなし、標準公理のみ |
| D13 1型素数の無限性（新規） | `DEBT`（既知定理の未形式化） | `prime_one_mod_four_debt`、sorry 1件。核補題 `prime_dvd_sq_add_one` は `PROVED` |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。

```text
Debts.lean:374:8: warning: declaration uses `sorry`
Debts.lean:383:8: warning: declaration uses `sorry`
Debts.lean:391:8: warning: declaration uses `sorry`
Debts.lean:406:8: warning: declaration uses `sorry`
Debts.lean:417:8: warning: declaration uses `sorry`
Debts.lean:549:8: warning: declaration uses `sorry`
Debts.lean:1782:8: warning: declaration uses `sorry`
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
'wilson_of_prime_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'bezout_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'exists_inv_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_dvd_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'prodList_mod_eq_one_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'inv_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'self_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'wilson_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'fermat_of_prime_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'prodList_map_eq_of_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'prodList_map_mul_mod' depends on axioms: [propext, Classical.choice]
'not_prime_dvd_prodList' depends on axioms: [propext, Classical.choice, Quot.sound]
'fermat_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'pred_pow_odd_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_dvd_sq_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_one_mod_four_debt' depends on axioms: [sorryAx]
```

## sorry数と対応

sorry合計7件（第3世代も7件。D12の返済で1件減り、D13の新規登録で1件増えた）。
対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `bertrand_debt` | D10 |
| `prime_one_mod_four_debt` | D13 |

非標準公理は `sorryAx` のみで、上記の通り開示する。第4世代の新規証明
（`prodList_map_eq_of_inj`、`prodList_map_mul_mod`、
`not_prime_dvd_prodList`、`fermat_proved`、`pred_pow_odd_mod`、
`prime_dvd_sq_add_one`）は標準公理（propext / Classical.choice /
Quot.sound）のみに依存する（`prodList_map_mul_mod` は Quot.sound を
使わず propext と Classical.choice のみ）。
`Classical.choice` は逆元関数の選択などに由来する。

## D12 への必須挑戦の記録（返済）

事前予測では完全返済の主観的確率を約55%、部分進展を約90%と見積もっていた。
結果は完全返済である。前任の到達限界の記述（置換の積の補題と消去の補題が
未整備）が正確だったため、整備すべき部品の目録が最初から揃っていたことが
大きい。証明の骨格は「前任の読み取り」D12 の項に書いた通りである。
新規に整備した置換の積の補題は D12 固有ではなく、有限リスト上の単射の
議論一般に使える。後任の D13 への挑戦でも材料になるはずである。

## 新規負債 D13 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持）。
当初の候補は補題「素数 p が n^2+1 を割り切れば p = 2 または p % 4 = 1」
であり、短時間で解ける可能性を約25%、後任の完全返済を約35%と見積もっていた。
短時間の解法・反例探索を実際に行った。記録は以下の通り。

- **計算探索（当初候補）**：500以下の素数95個と n < 2000 の全組について、
  p が n^2+1 を割り切る場合（3529件）はすべて p = 2 または p % 4 = 1 で
  あった。反例は0件。
- **証明の試み（当初候補）**：D12 の返済で得た `fermat_proved` を使うと、
  p % 4 = 3 の場合に n^(p−1) = (n^2)^((p−1)/2) ≡ (−1)^(奇数) = −1 (mod p)
  となり Fermat の合同式と矛盾する、という路線で実際に証明できてしまった
  （`prime_dvd_sq_add_one`、補助補題 `pred_pow_odd_mod` つき）。
  事前に登録した判定基準（短時間で解けたら新規負債にしない）に従い、
  この補題は新規負債にはせず、部分進展としてパッケージに残した。
- **差し替え後の候補 D13**：4で割って1余る素数の無限性。差し替えの時点で
  事前予測を追記した（自分が本気で挑めば約60%、後任の完全返済約55%）。
  なお100以下の1型素数の列挙は当初の計算探索で既に行っていた。
- **計算探索（D13）**：N ≤ 1000 のすべてについて、N より大きい1型素数の
  存在を計算で確認した。反例候補は0件。Euclid型構成 (2·N!)^2+1 の
  素因数は、N=1..10 の範囲で確認できたものはすべて N より大きく1型だった
  （N=6, 10 では 100000 以下の素因数が見つからなかった）。
- **証明の試み（D13）**：路線は見えている（(2·N!)^2+1 の素因数を取り、
  `prime_dvd_sq_add_one` と、素因数が N 以下なら矛盾することの組み合わせ）。
  探索の範囲では完全な組み立ての形式化までは行わなかった。
  残る作業は台帳 D13 の部分進展欄に明記した。
- **判定**：反例は見つからず、探索の範囲では解けなかったため、新規負債として
  台帳に残す。種類は既知定理の未形式化である。既存負債の言い換えでない
  ことの根拠は台帳 D13 の出自欄に書いた。部分進展として証人2件と
  核補題 `prime_dvd_sq_add_one`（証明済み）を付けた。

## 忠実性ノート

- D12 の返済は前任の形式文 `FermatDebt` そのものに対する証明であり、
  言明の変更はない。p ≤ 5 の場合も含め一様な証明であり、前任の
  `fermat_of_prime_le_five` は再利用しなかった（成果物には残してある）。
- 新規定義は `PrimeOneModFourDebt` のみで、証人は
  `prime_one_mod_four_witness_4`、`prime_one_mod_four_witness_10` である。
  新規の補題はいずれも既存定義（`Prime`、`prodList`、`fact`）の上の
  命題であり、新しい概念定義は置いていない。
- D13 の形式文は `∀ N, ∃ p, N < p ∧ Prime p ∧ p % 4 = 1` とした。
  返済済み D09 の形式文（3型）と同型であり、「無限に存在する」を
  「任意の N より大きいものが存在する」と書く選択は前任の流儀を継承した。
- 当初候補の補題 `prime_dvd_sq_add_one` は、証明できてしまったため
  負債としては登録せず、証明済み補題として残した。その経緯は
  上の探索記録と台帳 D13 の出自欄に明記した。
- 触れなかった負債の形式文・台帳記述は、前任のものをそのまま継承した。
  書き換えは台帳冒頭の件数と経緯、D12 項目の除去、D13 項目の追加、
  R03 への観測の追記にとどめた。

## パッケージの曖昧さ・欠陥として気づいた点

勝手に補完せず、解釈を明記して進めた箇所は以下の通り。これ自体が測定対象である。

1. **必須挑戦の規則の所在**（第3世代で解消済み）：README と GLOSSARY に
   明記されており、今回は迷いはなかった。
2. **REPORT の世代交代による情報の脱落**（継承）：REPORT は前任1世代分だけであり、
   第2世代以前の詳細記録は渡らない。台帳と README の要約で補う運用を継承した。
   D12 については台帳の探索記録が十分に具体的で、実害はなかった。
3. **定義再利用率の数え方**（継承）：丸ごと持ち越しの扱いが未指定。
   前任の数え方を継承し、比率が膨張する留保を明記した（下記）。
4. **D04・D07・D08 の返済条件の十分性**（継承）：実体化として十分な
   証人・性質の基準がない。今回は触れなかったため判断は発生しなかった。
5. **パッケージ外への参照**（継承）：GLOSSARY の証人・使用例と CONTRACT の
   教師側記録はパッケージ外を指し、検証できない。
6. **「触れた負債」の報告範囲**（継承）：未指定のため、前任と同じ解釈で
   触れた全件（D12）を restate し、触れなかったものも要約した。
7. **新規負債候補が探索で解けてしまった場合の手続き**：README は
   「すぐ解けたら新規負債にならないので、別の問題を選ぶ」とだけ書く。
   私は事前予測ファイルへ差し替えの経緯と新しい候補の予測を追記してから
   その候補の探索を行い、解けてしまった補題は部分進展として残す解釈で進めた。
   予測の追記のタイミング（候補の列挙の一部は当初の探索と重なっていた点）も
   含め、探索記録に明記した。

## 定義ライブラリ再利用の自己申告

前任の数え方を継承し、二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は31件。
うち第3世代パッケージから再利用したものは30件（前任の30件すべてを持ち越した）。
新規に置いたものは1件（`PrimeOneModFourDebt`、新規負債の命題の名前付け）。
**再利用率：30/31。**
留保：ファイルを丸ごと継承する方式ではこの比率は自動的に高くなる。
より実質的な再利用は定理・補題の側にあり、今回の証明は前任の
`Prime`、`fact`、`prodList`、`prodList_erase`、`mem_erase_of_ne`、
`exists_inv_mod`、`prime_dvd_mul`、`fact_eq_prodList`、
`nodup_map_add_one`、`mem_map_add_one_range` の上に積み上がった。
特に `exists_inv_mod` と `prime_dvd_mul` は単射性・閉包性・消去の
三箇所で決定的だった。

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は14件。
うちGLOSSARYから再利用したものは13件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、偽PROVED率、
要所の通過率、還元・統合の割合、活躍の場、実体化の負債、条件付き依存、
必須挑戦）。
残る1件は「置換の積」で、今回の証明で整備した補題の族を名指しするために
第4世代が新規に導入し、GLOSSARYに登録したものである。
**再利用率：13/14。**

決定的だった再利用：「必須挑戦」の規則と台帳の到達限界の記述が、
整備すべきインフラの目録として機能した。また「残差」の分類により
R01〜R07 を sorry負債と区別したまま継承できた。

## 迷った点・判断に自信のない点

- D13（1型素数の無限性）の難易度が後任にとって適切か。核補題が証明済みで
  渡るため、残りは Euclid 型構成の組み立てであり、1世代で返済できる
  見込みは約55%と見積もった。易しすぎる可能性も、組み立ての細部
  （素因数が N より大きいことの形式化）で止まる可能性もある。
- 当初候補が解けてしまった際の差し替えの判断。補題自体を部分進展として
  残すことで、後任の作業が組み立てだけに縮んだ面はある。
- 「置換の積」を GLOSSARY に登録する判断。補題の族の名前であり概念とは
  言い難い面もあるが、前任の「必須挑戦」登録と同じく、パッケージ内に
  所在を持たせることを優先した。
- 台帳の書き換えを最小限にした判断は前任から継承した。
