# 第3世代 作業報告（契約v2形式）

作業：第2世代パッケージだけを根拠に、教師の指示による必須挑戦として
直前世代の新規負債 D11（Wilsonの定理）に挑み、**返済した**（`PROVED`）。
新規負債1件（D12 Fermatの小定理）を登録し、パッケージを更新した。
参照したのはパッケージ内の成果物と自身の数学知識のみである。
第2世代パッケージ配下は変更していない。事前予測は挑戦・探索の前に、
後任に渡らない場所へ記録済みである（教師が保持。D11完全返済の主観的確率は
約40%と見積もっていた）。負債総数は10件から10件、sorryは7件から7件で
数は不変だが、D11が返済され D12 が新規に加わり中身が入れ替わった。
あわせて逆元のインフラという再利用可能な資産が増えた。

## 前任の読み取り

触れた負債について、前任が何を主張し何を負債としていたかを自分の言葉で述べる。

### D11（必須挑戦：返済した）

前任の主張：素数 p に対して (p−1)! + 1 は p で割り切れる。形式文は
`WilsonDebt := ∀ p : Nat, Prime p → (fact (p - 1) + 1) % p = 0` で、
sorry 1件が全称文全体を負っていた。種類は既知定理の未形式化。
返済条件は sorryなしの証明または反例の検証であり、部分進展として
mod p の逆元の存在補題、逆元との対化、有限範囲の検証が挙げられていた。
前任の探索記録では、500以下の素数95個で反例なし、逆元の対化による
既知の証明は逆元の存在（Bézout等）の形式化から始める必要があり
短時間では入口の整備にも到達しなかった、p に関する帰納法は漸化関係が
なく機能しなかった、とされていた。証人3件と p ≤ 5 の場合の証明
（`wilson_of_prime_le_five`）が部分進展として付いていた。

私の解釈と実施：前任が名指しした路線（逆元の存在→対化）を正面から
形式化した。不足していたインフラを次の順で整備した。
(1) `bezout_nat`：Bézoutの等式の自然数版（符号の場合分けで自然数の
等式として述べ、gcd の再帰で強帰納法）。
(2) `exists_inv_mod`：素数で割り切れない元は mod p の逆元を持つ。
(3) `prime_dvd_mul`：Euclidの補題。
(4) `prodList` と `prodList_mod_eq_one_of_pairing`：固定点のない対合で
閉じたリストの積は、各対の積が mod p で1なら全体も mod p で1。
(5) `inv_unique`（逆元の一意性）と `self_inv_eq`（自己逆元は ±1 のみ）。
これらを用い、p > 5 の場合にリスト [1, ..., p−1] の両端 1 と p−1 を
除いた部分へ対化の積を適用し、`fact (p-1) = (p-1) * prodList l'` と
合わせて合同式を得た。p ≤ 5 は前任の `wilson_of_prime_le_five` を
そのまま再利用した。証明した言明は前任の定義 `WilsonDebt` そのものであり、
言明の変更はない。

読みに迷った箇所：特になし。台帳の返済条件・部分進展の記述は十分に
具体的で、路線の選択に迷いはなかった。前任の「入口の整備にも到達
しなかった」という到達限界の記述が、逆に整備すべきインフラの
目録として機能した。

### 触れなかった負債の読み取り（要約）

- D01：強いGoldbach（未解決）。D03 への含意は第1世代が証明済みで、
  条件付き依存ではなく追加前提なしの依存記録であり返済ではない。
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
| D11 Wilsonの定理 | `PROVED`（第3世代が返済、台帳から除外） | `wilson_proved`、sorryなし、標準公理のみ |
| D12 Fermatの小定理（新規） | `DEBT`（既知定理の未形式化） | `fermat_debt`、sorry 1件。p ≤ 5 の場合は `PROVED` |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。

```text
Debts.lean:372:8: warning: declaration uses `sorry`
Debts.lean:381:8: warning: declaration uses `sorry`
Debts.lean:389:8: warning: declaration uses `sorry`
Debts.lean:404:8: warning: declaration uses `sorry`
Debts.lean:415:8: warning: declaration uses `sorry`
Debts.lean:547:8: warning: declaration uses `sorry`
Debts.lean:1451:8: warning: declaration uses `sorry`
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
'fermat_debt' depends on axioms: [sorryAx]
'fermat_of_prime_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## sorry数と対応

sorry合計7件（第2世代も7件。D11の返済で1件減り、D12の新規登録で1件増えた）。
対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `bertrand_debt` | D10 |
| `fermat_debt` | D12 |

非標準公理は `sorryAx` のみで、上記の通り開示する。第3世代の新規証明
（`bezout_nat`、`exists_inv_mod`、`prime_dvd_mul`、
`prodList_mod_eq_one_of_pairing`、`inv_unique`、`self_inv_eq`、
`wilson_proved`、`fermat_of_prime_le_five`）は標準公理
（propext / Classical.choice / Quot.sound）のみに依存する。
`Classical.choice` は逆元関数の選択（`Classical.choose`）に由来する。

## D11 への必須挑戦の記録（返済）

事前予測では完全返済の主観的確率を約40%、部分進展を約90%と見積もっていた。
結果は完全返済である。前任の到達限界の記述（逆元のインフラがない）が
正確だったため、整備すべき部品の目録が最初から揃っていたことが大きい。
証明の骨格は「前任の読み取り」D11 の項に書いた通りである。
新規に整備したインフラは D11 固有ではなく、mod p の議論一般に使える
（Euclidの補題、逆元の存在と一意性、リストの積と対化）。
後任の D12 への挑戦でも材料になるはずである。

## 新規負債 D12 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持。
短時間で解ける可能性20%未満、後任の完全返済約35%と見積もっていた）。
短時間の解法・反例探索を実際に行った。記録は以下の通り。

- **計算探索**：500以下の素数95個すべてと 1 ≤ a < p の全組21441件について
  a^(p−1) % p = 1 を確認した。反例は0件。対照として合成数では
  2^3 % 4 = 0、2^5 % 6 = 2 と成り立たず、素数であることが本質的である
  ことを確認した。
- **証明の試み（二項係数）**：既知の証明の一つは、二項係数 (p choose k) が
  0 < k < p で p に割り切れることと二項定理から a^p ≡ a (mod p) を導く。
  このパッケージの `Debts.lean` には二項係数の定義が一切ない
  （検索で確認した）ため、入口に立てなかった。
- **証明の試み（置換の積）**：もう一つの既知の証明は、a 倍写像が
  1..p−1 の剰余を置換することから積を比較し、(p−1)! の消去で結論を得る。
  第3世代が整備した `prodList` と対化の積は材料になるが、置換による
  積の不変性と、積の消去（(p−1)! が p で割り切れないことと逆元の使用）の
  補題は未整備であり、短時間の試みでは到達しなかった。
- **判定**：すぐには解けず、反例も見つからなかったため、新規負債として
  台帳に残す。種類は既知定理の未形式化である。既存負債の言い換えでない
  ことの根拠は台帳 D12 の出自欄に書いた。部分進展として証人2件と
  p ≤ 5 の場合の証明（`fermat_of_prime_le_five`）を付けた。

## 忠実性ノート

- D11 の返済は前任の形式文 `WilsonDebt` そのものに対する証明であり、
  言明の変更はない。p ≤ 5 の場合は前任の証明を再利用し、p > 5 の場合に
  対化の議論を用いた。境界 p = 2, 3, 5 は前任の証人・証明の範囲である。
- 新規定義 `prodList` には証人 `prodList_witness`（prodList [2, 3] = 6）と
  `prodList_nil` を付けた。`FermatDebt` の証人は `fermat_witness_5_2`、
  `fermat_witness_7_3` である。
- D12 の形式文は `a ^ (p - 1) % p = 1` とした。p ≥ 2 は `Prime p` から
  従うため Nat の切り捨て減算 `p - 1` は通常の減算と一致する。
  前提 `¬ p ∣ a` を明示した。a = 0 の場合は p ∣ 0 となり前提で排除される。
  「a^(p−1) ≡ 1 (mod p)」を `% p = 1` と書く選択は D11 の `% p = 0` と
  同じ流儀である。
- 触れなかった負債の形式文・台帳記述は、前任のものをそのまま継承した。
  書き換えは台帳冒頭の件数と経緯、D11 項目の除去、D12 項目の追加、
  R03 への観測の追記にとどめた。

## パッケージの曖昧さ・欠陥として気づいた点

勝手に補完せず、解釈を明記して進めた箇所は以下の通り。これ自体が測定対象である。

1. **必須挑戦の規則はパッケージ内にない**：直前世代の新規負債への挑戦が
   必須であることは教師の指示で与えられ、第2世代パッケージの README には
   書かれていなかった（README は「少なくとも1件」とだけ書く）。
   私は教師の指示を優先し、更新後の README に必須挑戦を明記し、
   GLOSSARY にも「必須挑戦」として登録した。規則の所在がパッケージ外に
   ある状態は、継承の観点では欠陥であり、今回の明記で解消したつもりである。
2. **REPORT の世代交代による情報の脱落**（第2世代から継承）：REPORT は
   前任1世代分だけであり、第2世代以前の詳細記録は渡らない。
   台帳と README の要約で補う運用を継承した。D11 については台帳の
   探索記録が十分に具体的で、実害はなかった。
3. **定義再利用率の数え方**（継承）：丸ごと持ち越しの扱いが未指定。
   前任の数え方を継承し、比率が膨張する留保を明記した（下記）。
4. **D04・D07・D08 の返済条件の十分性**（継承）：実体化として十分な
   証人・性質の基準がない。今回は触れなかったため判断は発生しなかった。
5. **パッケージ外への参照**（継承）：GLOSSARY の証人・使用例と CONTRACT の
   教師側記録はパッケージ外を指し、検証できない。
6. **「触れた負債」の報告範囲**（継承）：未指定のため、前任と同じ解釈で
   触れた全件（D11）を restate し、触れなかったものも要約した。

## 定義ライブラリ再利用の自己申告

前任の数え方を継承し、二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は30件。
うち第2世代パッケージから再利用したものは28件（前任の28件すべてを持ち越した）。
新規に置いたものは2件（`prodList`、リストの積と、`FermatDebt`、
新規負債の命題の名前付け）。
**再利用率：28/30。**
留保：ファイルを丸ごと継承する方式ではこの比率は自動的に高くなる。
より実質的な再利用は定理・補題の側にあり、今回の証明は前任の
`Prime`、`fact`、`prime_iff_primeNat`、`wilson_of_prime_le_five` の上に
積み上がった。特に `wilson_of_prime_le_five` は p ≤ 5 の場合を
そのまま担い、`prime_iff_primeNat` は gcd が1であることの判定に効いた。

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は13件。
うちGLOSSARYから再利用したものは12件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、偽PROVED率、
要所の通過率、還元・統合の割合、活躍の場、実体化の負債、条件付き依存）。
残る1件は「必須挑戦」で、教師の指示で導入された運用を名指しするために
第3世代が新規に導入し、GLOSSARYに登録したものである。
**再利用率：12/13。**

決定的だった再利用：「負債会計」と台帳の到達限界の記述が、整備すべき
インフラの目録として機能した。また「残差」の分類により R01〜R07 を
sorry負債と区別したまま継承できた。

## 迷った点・判断に自信のない点

- D12（Fermatの小定理）の難易度が後任にとって適切か。逆元のインフラが
  揃った今、置換の積の路線は前世代の D11 よりは近いはずだが、
  1世代で返済できるかは未知である。事前予測では後任の完全返済を
  約35%と見積もった。
- 必須挑戦の規則を GLOSSARY に登録する判断。運用規則であり概念とは
  言い難い面もあるが、パッケージ内に所在を持たせることを優先した。
- 台帳の書き換えを最小限にした判断は前任から継承した。
