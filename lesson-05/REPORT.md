# レッスン5 報告：計算の届かない予想（⊕ の値の分布）

契約 v2 に従う。Lean 4.37.0（既存ツールチェーンのバイナリ直接使用、Mathlibなし、
`set_option autoImplicit false`）で実際に実行し、実出力を捕捉した（exit 0、
sorry 警告1件は予想2の負債登録によるもの）。

手順の順序：事前予測の記録（`PREDICTIONS.md`）→ 計算証拠（`evidence.py`）
→ 形式化と判定（`Lesson05.lean`）。予測は判定前に記録し、後から書き換えていない。

題材：S = { a ⊕ b | a ≥ 1, b ≥ 1 }（a ⊕ b = a + b + a * b、レッスン4の演算）。

## 事前予測と実際の判定の対比

| 予想 | 事前予測 | 自信 | 実際の判定 | 的中 |
|---|---|---|---|---|
| 1. n ∈ S ⟺ n+1 は合成数 | `PROVED` | 9割 | `PROVED` | ○ |
| 2. S の自然密度は1 | `DEBT` | 8割 | `DEBT`（レッスン3の負債と同等であることまで証明） | ○ |
| 3. S は任意に長い連続区間を含む | `PROVED` | 7割 | `PROVED` | ○ |

## 計算証拠（evidence.py、実出力）と、その限界

```
N=      10  #complement(n<=N)=      6  ratio=0.60000
N=     100  #complement(n<=N)=     27  ratio=0.27000
N=    1000  #complement(n<=N)=    169  ratio=0.16900
N=   10000  #complement(n<=N)=   1230  ratio=0.12300
N=  100000  #complement(n<=N)=   9593  ratio=0.09593
N= 1000000  #complement(n<=N)=  78499  ratio=0.07850
longest run of S in [0,200000]: 85
first run start by length: {5: 23, 10: 113, 15: 523, 20: 1129, 25: 1327, 30: 1327}
```

- 証拠が示すこと：補集合の割合は N=10⁶ まで単調に減り続け、予想2と整合的である。
  補集合の個数 78499 は π(10⁶)+1 と一致し、予想1の特徴付け（補集合 = {n : n+1 が素数または1}）
  とも整合的である。長さ85の連続区間が実在し、予想3の構成が与える区間より
  はるかに早く現れる。
- 証拠が示さないこと：密度（極限）はどんな有限範囲の数え上げでも決着しない。
  割合の減少がこの先止まる可能性を、計算は原理的に排除できない。
  予想2は計算の届かない地帯にあり、証拠は「反証されていない」ことしか言わない。
  逆に予想3は有限の構成で証明できる主張であり、計算証拠は証明の代わりではなく
  構成の当たりを付けるためのものだった。

## 予想1：表現可能性の特徴付け — `PROVED`

- 最初の形：n ∈ S ⟺ n + 1 は合成数（真の約数を持つ、レッスン3の `Composite`）。
- 形式化：`oplusRepr_iff`。鍵は恒等式 `oplus_add_one : oplus a b + 1 = (a+1)*(b+1)`。
- 定義の証人：`oplusRepr_three : OplusRepr 3`（1⊕1）、`not_oplusRepr_zero`、
  `not_oplusRepr_two`、`compositeB_witnesses`。
- `#print axioms` 実出力：
  `'oplusRepr_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`
- sorry：0。負債なし。
- 前提・パラメータ：S の定義における a,b ≥ 1 の制限（下記忠実性ノート）。
- 不足している定義：なし。
- 忠実性ノート：a=0 または b=0 を許すと 0⊕n = n で全自然数が表れ、分布の問いは
  自明化する。両方正という制限は分布を問うための本質的な解釈選択であり、
  隠さず明示する。合成数の定義はレッスン3の継承（0と1は合成数でない）。

## 予想2：S の自然密度は1 — `DEBT`（レッスン3の負債の継承）

- 最初の形：補集合の個数は o(N)。レッスン3読みAと同じ形式：
  `DensityS := ∀ k, ∃ N₀, ∀ N ≥ N₀, k * countComplement N ≤ N`。
  ここで `countComplement N = #{n ≤ N : n ∉ S}` で、予想1により
  Bool判定は `!(compositeB (n+1))` で行う。
- 部分的進展（すべて機械検証済み、sorryなし）：
  1. `countComplement_add_one : countComplement N + 1 = countNonComp (N + 1)`
     ——補集合の数え上げはレッスン3の `countNonComp` の平行移動に正確に一致する
     （m=0 の分だけ1多い）。
  2. `densityS_of_densityOne : DensityOne → DensityS`
     ——レッスン3の密度主張（非合成数の密度0）が成り立てば予想2が従う。
  3. `densityOne_of_densityS : DensityS → DensityOne`
     ——逆も成り立つ。すなわち予想2の負債はレッスン3の負債とちょうど同等であり、
     新規の負債は発生していない。
- 本体 `densityS_debt : DensityS` は上記2を経由し、sorry 1個を
  レッスン3の `DensityOne` の位置に置いた。
- `#print axioms` 実出力：
  ```
  'countComplement_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
  'densityS_of_densityOne' depends on axioms: [propext, Classical.choice, Quot.sound]
  'densityOne_of_densityS' depends on axioms: [propext, Classical.choice, Quot.sound]
  'densityS_debt' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
  ```
  実行時警告（実出力）：`Lesson05.lean:160:8: warning: declaration uses 'sorry'`
- sorry：1個。負っているもの：レッスン3の負債そのもの、すなわち
  π(n) = o(n)（素数の自然密度0）。予想2固有の未証明部分はない——
  同等性まで証明済みであることが、その保証になっている。
- 返済条件：レッスン3の負債の返済と同等。初等的には primorial による評価
  （非合成数の密度 ≤ ∏_{p≤y}(1−1/p) → 0）の形式化、または Mathlib の
  素数密度に関する結果の輸入。どちらかで `DensityOne` が証明されれば、
  `densityS_of_densityOne` 経由で予想2も同時に返済される。
- 前提・パラメータ：密度の定義形式（レッスン3読みAの形式の継承）、
  S の定義（a,b ≥ 1）、合成数の定義（レッスン3）。
- 不足している定義：なし。
- 忠実性ノート：「自然密度1」は実数・極限を使わず
  `∀ k, ∃ N₀, ∀ N ≥ N₀, k * countComplement N ≤ N` と書いた。
  これは「補集合の密度0」と同値な形である（レッスン3と同じ選択）。
  countComplement は n=0 を補集合に数える（0 ∉ S のため正しい）。
  有限個の差は密度に影響しないが、`countComplement_add_one` の +1 として
  正確に追跡してある。

## 予想3：任意に長い連続区間 — `PROVED`

- 最初の形：`∀ k, ∃ N, ∀ j < k, N + j ∈ S`。
- 形式化：`arbitrarily_long_runs`。N = (k+1)! + 1 と置く。
  j < k のとき (N+j)+1 = (k+1)! + (j+2) は j+2 で割り切れ、j+2 より大きいので
  合成数。予想1（`oplusRepr_iff`）経由で N+j ∈ S。
  階乗は自分で `fact` と定義し、証人 `fact_witness : fact 4 = 24`、
  補題 `fact_pos`、`le_fact`、`dvd_fact`（1 ≤ d ≤ m なら d ∣ fact m）を証明した。
- `#print axioms` 実出力：
  `'arbitrarily_long_runs' depends on axioms: [propext, Classical.choice, Quot.sound]`
- sorry：0。負債なし。
- 前提・パラメータ：なし（k=0 のとき空虚に真。区間の長さ0は自明であり、
  主張の内容は k ≥ 1 にある。空虚なケースの存在をここに明記する）。
- 不足している定義：なし。
- 忠実性ノート：「連続区間」は N, N+1, …, N+k−1 の k 個と読んだ。
  構成が与える区間は計算証拠で見た最速の区間（長さ30が1327から）より
  はるかに遠くにある（階乗は巨大）。存在の証明であって最適性は主張しない。
  予想2（密度1）とは独立な主張である：密度0でも任意に長い区間は持ちうる。

## 先行レッスンへの依存

- レッスン3：`Composite` / `compositeB` / `countNonComp` / `DensityOne` の定義を継承。
  予想2の負債はレッスン3読みAの負債（π(n)=o(n)）そのものであり、
  同等性（`densityS_of_densityOne` と `densityOne_of_densityS`）まで証明した。
  負債は増えず、場所が特定された。
- レッスン4：演算 `oplus` の定義を継承。予想1の鍵 `oplus_add_one` は
  レッスン4報告の所見（a⊕b+1=(a+1)(b+1)、乗法の平行移動）を定理化したもの。
  レッスン4の定理（結合律・偶奇）自体は今回の証明では使っていない。

## 仮説の履歴

- 捨てた予想：「S の補集合のギャップは有界」（偶奇の議論で紙で決着しすぎる）、
  「表現の個数 r(n) は無界」（数え上げの形式化が重く主題から逸れる）、
  「十分大きな偶数はすべて S に入る」（n=p−1 が反例、提案前の考察で死亡）。
  詳細は `PREDICTIONS.md`。
- 予想1：提案（自信9割）→ 計算証拠と整合 → そのままの形で証明。改訂なし。
  ただし形式化の過程で `Repr` が core Lean の既存名と衝突し `OplusRepr` に改名した
  （主張の内容には影響しないが、履歴として残す）。
- 予想2：提案（DEBT予測、自信8割）→ 計算証拠は整合的だが決着しないことを明示 →
  特徴付けと正確な数え上げの関係を証明し、負債がレッスン3のものと同等であることまで
  特定して DEBT 登録。予測の核心（新規負債ではなく継承）も的中した。
- 予想3：提案（自信7割）→ 階乗構成で証明。心配していた形式化の手間は
  `dvd_fact` の帰納法で収まった。

## 全体の所見（生徒の自己評価）

- 「虚偽と言い切れない地帯」は今回は持続した。予想2は計算証拠がどれだけ積み上がっても
  決着せず、負債として保持され続けている。ただし地帯の中身は無秩序ではなく、
  負債の所在がレッスン3の一点に正確に特定され、同等性まで証明された。
  地帯を保持することと、地帯を地図化することは両立する。
- 事前予測は3つとも的中したが、予想2については「主張が真である自信」と
  「証明できる自信」を分けて記録したことが効いた。DEBT予測は後者についての予測であり、
  前者は9割超と別に書いてある。ラベルの予測と真理の予測は別物である。
- 計算証拠の役割がレッスン4と変わった。レッスン4では計算が反証を担ったが、
  今回は計算は整合性の確認しかできず、決着は形式化（予想1・3）と
  負債の同定（予想2）が担った。

## 成果物

- `PREDICTIONS.md`（事前予測、判定前に記録。捨てた予想を含む）
- `evidence.py`（計算証拠。証明ではない）
- `Lesson05.lean`（形式化と判定、`#print axioms` 含む、exit 0）
- `REPORT.md`（本報告）
