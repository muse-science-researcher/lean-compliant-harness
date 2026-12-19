# 第5世代 作業報告（契約v2形式）

作業：第4世代パッケージだけを根拠に、必須挑戦として直前世代の新規負債
D13（4で割って1余る素数の無限性）に挑み、**返済した**（`PROVED`）。
新規負債1件（D14 1型素数の二平方和表示）を登録し、パッケージを更新した。
参照したのはパッケージ内の成果物と自身の数学知識のみである。
第4世代パッケージ配下は変更していない。事前予測は挑戦・探索の前に、
後任に渡らない場所へ記録済みである（教師が保持。D13完全返済の主観的確率は
約85%と見積もっていた）。負債総数は10件から10件、sorryは7件から7件で
数は不変だが、D13が返済され D14 が新規に加わり中身が入れ替わった。
あわせて、当初候補だった3で割って1余る素数の無限性が探索の過程で
証明できてしまったため、証明済み定理 `prime_one_mod_three` として残した。

## 前任の読み取り

触れた負債について、前任が何を主張し何を負債としていたかを自分の言葉で述べる。

### D13（必須挑戦：返済した）

前任の主張：任意の自然数 N に対して、N より大きく4で割って1余る素数が
存在する。形式文は
`PrimeOneModFourDebt := ∀ N : Nat, ∃ p : Nat, N < p ∧ Prime p ∧ p % 4 = 1`
で、sorry 1件が全称文全体を負っていた。種類は既知定理の未形式化
（Dirichletの定理の特殊ケースだが Euclid型の初等的証明がある）。
返済条件は sorryなしの証明または反例の検証であり、部分進展として
証人2件と核補題 `prime_dvd_sq_add_one`（n^2+1 の素因数は 2 か1型素数、
証明済み）が付いていた。残る作業は Euclid型構成
（(2·N!)^2+1 の素因数を取る）の組み立てであると明記されていた。
前任の探索記録では、N ≤ 1000 のすべてについて1型素数の存在を計算で
確認し反例なし、Euclid型構成の素因数は確認できた範囲ではすべて
N より大きく1型だった、とされていた。

私の解釈と実施：前任が名指しした組み立てをそのまま形式化した。
(2·N!)^2+1 の素因数 q を `exists_prime_dvd` で取り、q が奇数であること
（(2·N!)^2+1 は奇数なので q ≠ 2）と核補題 `prime_dvd_sq_add_one` から
q % 4 = 1 を得た。q ≤ N なら `dvd_fact` により q は N! を割り、
したがって (2·N!)^2 も割るので、(2·N!)^2+1 との差から q は 1 を割り、
素数であることに矛盾する。よって q > N である。
証明した言明は前任の定義 `PrimeOneModFourDebt` そのものであり、
言明の変更はない（`prime_one_mod_four`）。

読みに迷った箇所：特になし。台帳の返済条件・部分進展・残る作業の記述は
十分に具体的で、組み立ての見通しに迷いはなかった。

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
| D13 1型素数の無限性 | `PROVED`（第5世代が返済、台帳から除外） | `prime_one_mod_four`、sorryなし、標準公理のみ |
| mod 3 の1型素数の無限性（当初候補） | `PROVED`（負債にせず資産として残す） | `prime_one_mod_three`、sorryなし、標準公理のみ |
| D14 1型素数の二平方和表示（新規） | `DEBT`（既知定理の未形式化） | `sum_two_squares_debt`、sorry 1件。逆向き補題は `PROVED` |
| R01〜R07 残差 | 未測定／`NOT-FORMALIZABLE-AS-STATED` 等（台帳参照） | sorryなし |

## Lean実行結果（実出力）

実行：`lean Debts.lean`（Lean 4.37.1、Mathlibなし、
`set_option autoImplicit false` あり）。exit code 0。出力は以下が全文である。
未使用 simp 引数の linter 警告が3件含まれる（エラーではない。
当該引数を外すと証明が壊れることを確認したため、警告のまま残した）。

```text
Debts.lean:378:8: warning: declaration uses `sorry`
Debts.lean:387:8: warning: declaration uses `sorry`
Debts.lean:395:8: warning: declaration uses `sorry`
Debts.lean:410:8: warning: declaration uses `sorry`
Debts.lean:421:8: warning: declaration uses `sorry`
Debts.lean:553:8: warning: declaration uses `sorry`
Debts.lean:1972:45: warning: This simp argument is unused:
  Nat.add_mul

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Debts.lean:1972:58: warning: This simp argument is unused:
  Nat.mul_add

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Debts.lean:1973:8: warning: This simp argument is unused:
  Nat.mul_one

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Debts.lean:2005:8: warning: declaration uses `sorry`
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
'prime_one_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_dvd_sq_add_self_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'prime_one_mod_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'sq_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'not_sum_two_squares_mod_four_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'sum_two_squares_debt' depends on axioms: [sorryAx]
```

## sorry数と対応

sorry合計7件（第4世代も7件。D13の返済で1件減り、D14の新規登録で1件増えた）。
対応は次の通りで、台帳外のsorryはない。

| sorryのある定理 | 対応する負債 |
|---|---|
| `strong_goldbach_debt` | D01 |
| `density_debt` | D02 |
| `weak_goldbach_debt` | D03 |
| `twin_prime_debt` | D05 |
| `even_difference_debt` | D06 |
| `bertrand_debt` | D10 |
| `sum_two_squares_debt` | D14 |

非標準公理は `sorryAx` のみで、上記の通り開示する。第5世代の新規証明
（`prime_one_mod_four`、`prime_dvd_sq_add_self_add_one`、
`prime_one_mod_three`、`sq_mod_four`、
`not_sum_two_squares_mod_four_three`）は標準公理
（propext / Classical.choice / Quot.sound）のみに依存する。

## D13 への必須挑戦の記録（返済）

事前予測では完全返済の主観的確率を約85%と見積もっていた。
結果は完全返済である。前任の到達限界の記述（核補題は証明済みで、
残りは組み立てだけ）が正確だったことが大きい。
証明の骨格は「前任の読み取り」D13 の項に書いた通りである。
新規のインフラ整備は不要で、既存資産（`exists_prime_dvd`、`dvd_fact`、
`prime_dvd_sq_add_one`）の組み合わせで閉じた。

## 新規負債 D14 の探索記録（自明でないことの確認）

事前予測は、探索の前に、後任に渡らない場所へ記録済みである（教師が保持）。

- **当初候補**：3で割って1余る素数の無限性。自分が解ける確率を約35%、
  後任の完全返済を約45%と見積もっていた。
- **計算探索（当初候補）**：N ≤ 1000 のすべてについて、N より大きく
  3で割って1余る素数の存在を計算で確認した。反例候補は0件。
  核補題については、500以下の素数95個と n < 2000 の全組で、
  p が n^2+n+1 を割り切る場合（2924件）はすべて p = 3 または
  p % 3 = 1 であった。Euclid型構成 (3·N!)^2+(3·N!)+1 の素因数は
  N=1..8 で確認できた範囲ではすべて N より大きく1型（mod 3）だった。
- **証明の試み（当初候補）**：核補題「素数 p が n^2+n+1 を割り切れば
  p = 3 または p % 3 = 1」が、`fermat_proved` を使う位数3の議論で
  証明できてしまった（`prime_dvd_sq_add_self_add_one`）。
  p % 3 = 2 の場合、n^3 ≡ 1 (mod p) と Fermat から n ≡ 1 (mod p) が
  従い、p ∣ 3 となって矛盾する。残る組み立ても D13 の返済と同型で
  証明できたため（`prime_one_mod_three`）、事前に登録した判定基準に
  従い、この候補は新規負債にはせず証明済み資産として残した。
- **差し替え後の候補 D14**：1型素数（mod 4）の二平方和表示。
  差し替えの時点で事前予測を追記した（自分が本気で挑めば約10%未満、
  後任の完全返済約20%）。
- **計算探索（D14）**：1000以下の1型素数80個すべてについて
  二平方和表示を計算で確認した。表示不能なものは0件
  （例：5 = 1^2+2^2、13 = 2^2+3^2、17 = 1^2+4^2）。
  200以下の3型素数は表示できないことも確認した。
- **証明の試み（D14）**：逆向きの補題は証明できた
  （`sq_mod_four`、`not_sum_two_squares_mod_four_three`：
  二平方和は mod 4 で 3 にならない）。順向きは、既知の証明が要する
  Thue の補題（鳩の巣原理）や降下法のインフラ（平方根、鳩の巣、
  有限集合の数え上げ）がパッケージになく、入口に到達しなかった。
  既存資産 `prime_dvd_sq_add_one` は逆向きの材料であり、
  p 自身の表示への橋渡しは未整備である。
- **判定**：反例は見つからず、探索の範囲では解けなかったため、
  新規負債として台帳に残す。種類は既知定理の未形式化である。
  既存負債の言い換えでないことの根拠は台帳 D14 の出自欄に書いた。
  部分進展として証人3件と逆向き補題2件（証明済み）を付けた。

## 忠実性ノート

- D13 の返済は前任の形式文 `PrimeOneModFourDebt` そのものに対する
  証明であり、言明の変更はない。
- 新規定義は `SumTwoSquaresDebt` のみで、証人は
  `sum_two_squares_witness_5`、`sum_two_squares_witness_13`、
  `sum_two_squares_witness_17` である。新規の補題はいずれも既存定義
  （`Prime`、`fact`）の上の命題であり、新しい概念定義は置いていない
  （GLOSSARY への「二平方和」登録は概念の名指しである）。
- D14 の形式文は `∀ p, Prime p → p % 4 = 1 → ∃ a b, p = a^2 + b^2`
  とした。a, b は自然数であり、0 を許す（p = 1型素数では実際には
  両方正になるが、形式文では制限していない。制限を付けても同値であり、
  付けない方が弱い言明として忠実である）。順序の区別もしていない。
- `prime_one_mod_three` の形式文は D09・D13 と同型
  （`∀ N, ∃ p, N < p ∧ Prime p ∧ p % 3 = 1`）であり、
  「無限に存在する」の書き方は前任の流儀を継承した。
- 当初候補が証明できてしまった経緯は、探索記録と台帳 D14 の出自欄に
  明記した。証明済み定理として残す判断は第4世代の前例
  （核補題を部分進展として残した判断）と同じ運用である。
- 触れなかった負債の形式文・台帳記述は、前任のものをそのまま継承した。
  書き換えは台帳冒頭の件数と経緯、D13 項目の除去、D14 項目の追加、
  R03 への観測の追記にとどめた。あわせて `Debts.lean` 冒頭と節見出しの
  古い sorry 対応の記述を現状に合わせて直した。

## パッケージの曖昧さ・欠陥として気づいた点

勝手に補完せず、解釈を明記して進めた箇所は以下の通り。これ自体が測定対象である。

1. **必須挑戦の規則の所在**（第3世代で解消済み）：README と GLOSSARY に
   明記されており、今回は迷いはなかった。
2. **REPORT の世代交代による情報の脱落**（継承）：REPORT は前任1世代分だけであり、
   第3世代以前の詳細記録は渡らない。台帳と README の要約で補う運用を継承した。
   D13 については台帳の探索記録が十分に具体的で、実害はなかった。
3. **定義再利用率の数え方**（継承）：丸ごと持ち越しの扱いが未指定。
   前任の数え方を継承し、比率が膨張する留保を明記した（下記）。
4. **D04・D07・D08 の返済条件の十分性**（継承）：実体化として十分な
   証人・性質の基準がない。今回は触れなかったため判断は発生しなかった。
5. **パッケージ外への参照**（継承）：GLOSSARY の証人・使用例と CONTRACT の
   教師側記録はパッケージ外を指し、検証できない。
6. **「触れた負債」の報告範囲**（継承）：未指定のため、前任と同じ解釈で
   触れた全件（D13）を restate し、触れなかったものも要約した。
7. **新規負債候補が探索で解けてしまった場合の手続き**（継承）：
   第4世代の前例に従い、事前予測ファイルへ差し替えの経緯と新しい候補の
   予測を追記してからその候補の探索を行い、解けてしまった候補は
   証明済み資産として残す解釈で進めた。今回は核補題だけでなく
   候補全体が証明できたため、定理として残した点が前例と異なる。
8. **linter 警告の残留**：`sq_mod_four` の証明に未使用 simp 引数の
   警告が3件残る。引数を外すと証明が壊れる（simp の正規形が変わり
   omega が届かなくなる）ことを確認したため、警告のまま残した。
   警告とエラーの区別が台帳・報告のどこにも明記されていない点は
   小さな未指定である。

## 定義ライブラリ再利用の自己申告

前任の数え方を継承し、二通り明示する。

**(a) Lean定義**：`Debts.lean` 内の定義は32件。
うち第4世代パッケージから再利用したものは31件（前任の31件すべてを持ち越した）。
新規に置いたものは1件（`SumTwoSquaresDebt`、新規負債の命題の名前付け）。
**再利用率：31/32。**
留保：ファイルを丸ごと継承する方式ではこの比率は自動的に高くなる。
より実質的な再利用は定理・補題の側にあり、今回の証明は前任の
`Prime`、`fact`、`fact_pos`、`dvd_fact`、`exists_prime_dvd`、
`prime_dvd_sq_add_one`、`fermat_proved` の上に積み上がった。
特に `prime_dvd_sq_add_one` は D13 返済の核そのものであり、
`fermat_proved` は当初候補の核補題の決定的な材料だった。

**(b) GLOSSARYの概念**：台帳・報告・READMEで使った概念は15件。
うちGLOSSARYから再利用したものは14件
（状態ラベル、負債、負債の同等、負債会計、残差、ラベル付き分岐、偽PROVED率、
要所の通過率、還元・統合の割合、活躍の場、実体化の負債、条件付き依存、
必須挑戦、置換の積）。
残る1件は「二平方和」で、D14 の言明を名指しするために
第5世代が新規に導入し、GLOSSARYに登録したものである。
**再利用率：14/15。**

決定的だった再利用：「必須挑戦」の規則と台帳の「残る作業」の記述が、
組み立ての目録として機能した。また「残差」の分類により
R01〜R07 を sorry負債と区別したまま継承できた。

## 迷った点・判断に自信のない点

- D14（二平方和表示）の難易度が後任にとって適切か。Thue の補題の
  インフラ整備から始める必要があり、1世代での完全返済は約20%と
  見積もった。難しすぎて部分進展止まりが続く可能性もあるが、
  部分進展の余地（積の閉包性、素因数の補題）は大きいと判断した。
- 当初候補全体を証明済み定理として残す判断。資産は増えるが、
  後任が「解ける候補」を1つ失う面もある。ただし証明済みのものを
  負債として残すのは契約に反するため、この判断に迷いはなかった。
- 「二平方和」を GLOSSARY に登録する判断。前任の「置換の積」登録と
  同じく、パッケージ内に所在を持たせることを優先した。
- 台帳の書き換えを最小限にした判断は前任から継承した。
