set_option autoImplicit false

/- レッスン8 第2パス：定義を提案として置き、条件付き核を形式化する。
   定義はすべて提案。判定が定義で変わる場合は分岐を保持する。 -/

/- ============================================================
   主張1「信頼性は正確さではなく、誤りが通過できない構造から来る」
   提案定義：
   - 正確さ := 提案のうち正しいものの割合（correctProposed / 全提案）
   - 信頼性 := 受理された出力のうち正しいものの割合
   - 誤りが通過できない構造 := 健全な門（wrongAccepted = 0）＋被覆（correctAccepted > 0）
   信頼性の比較は分数を避け、交叉乗算で表す。
   ============================================================ -/

structure Pipeline where
  correctProposed : Nat
  wrongProposed : Nat
  correctAccepted : Nat
  wrongAccepted : Nat

/-- 証人：正確さは低い（正1・誤99）が健全な門を持つパイプライン -/
def lowAccuracySoundGate : Pipeline := ⟨1, 99, 1, 0⟩

/-- 証人：正確さは高い（正990・誤10）が門が不完全なパイプライン -/
def highAccuracyLeakyGate : Pipeline := ⟨990, 10, 990, 1⟩

/-- 健全な門＋被覆があれば、信頼性は最大（受理出力はすべて正しい）。
    提案者の正確さはこの含意に現れない。
    注：被覆の仮定は不等式自体には不要（受理が空でも不等式は空虚に成り立つ）。
    信頼性という概念が空虚にならないための意味的前提として置く。 -/
theorem sound_gate_max_reliability (p : Pipeline)
    (hSound : p.wrongAccepted = 0) (_hCover : 0 < p.correctAccepted)
    (q : Pipeline) :
    q.correctAccepted * (p.correctAccepted + p.wrongAccepted)
      ≤ p.correctAccepted * (q.correctAccepted + q.wrongAccepted) := by
  rw [hSound, Nat.add_zero, Nat.mul_add, Nat.mul_comm q.correctAccepted p.correctAccepted]
  exact Nat.le_add_right _ _

/-- 正確さが任意に低くても、健全な門があれば信頼性は最大にできる。
    誤提案の数をいくら増やしても含意は壊れない。 -/
theorem reliability_without_accuracy (n : Nat) :
    ∃ p : Pipeline, p.correctProposed = 1 ∧ p.wrongProposed = n ∧
      p.wrongAccepted = 0 ∧ 0 < p.correctAccepted := by
  exact ⟨⟨1, n, 1, 0⟩, rfl, rfl, rfl, Nat.one_pos⟩

/-- 具体例：正確さ990/1000・門が漏れるパイプラインより、
    正確さ1/100・健全な門のパイプラインの方が信頼性が高い（交叉乗算で判定）。 -/
theorem leaky_high_accuracy_loses :
    highAccuracyLeakyGate.correctAccepted
        * (lowAccuracySoundGate.correctAccepted + lowAccuracySoundGate.wrongAccepted)
      ≤ lowAccuracySoundGate.correctAccepted
        * (highAccuracyLeakyGate.correctAccepted + highAccuracyLeakyGate.wrongAccepted) := by
  decide

/-- 逆向きの留保：門が不完全（誤りが1つでも受理される）なら信頼性は最大にならない。
    「誤りが通過できない」は完全な遮断でなければ主張はそのままでは成り立たない。 -/
theorem leaky_gate_not_max (p : Pipeline) (hLeak : 0 < p.wrongAccepted) :
    p.correctAccepted * (1 + 0) < 1 * (p.correctAccepted + p.wrongAccepted) := by
  simp
  omega

#print axioms sound_gate_max_reliability
#print axioms reliability_without_accuracy
#print axioms leaky_high_accuracy_loses
#print axioms leaky_gate_not_max

/- ============================================================
   主張2「形式層は薄く保ち、意味の勾配は連続層に置くべきだ」（規範的主張）
   提案定義：
   - 形式層 := 離散的で機械検査可能な表現の層。連続層 := 勾配のある表現の層。
   - 薄い := 形式層の担当範囲が小さいこと（ここでは検証可能性スコア低・柔軟性スコア高
     の設計として操作化。数値は実測ではなくパラメータの置き方を示すためのもの）
   - べき := 価値関数の重み t（検証可能性への重み）に対する選好としてパラメータ化。
   示すのは「選好は重みで反転する」こと。重みの選択自体は規範的残差。
   ============================================================ -/

/-- 薄い形式層の設計スコア：検証可能性3、柔軟性（勾配の保持）9 -/
def scoreThin (t : Int) : Int := t * 3 + (10 - t) * 9

/-- 厚い形式層の設計スコア：検証可能性9、柔軟性3 -/
def scoreThick (t : Int) : Int := t * 9 + (10 - t) * 3

theorem score_diff (t : Int) : scoreThin t - scoreThick t = 60 - 12 * t := by
  unfold scoreThin scoreThick
  omega

/-- 検証可能性への重みが小さい（t < 5）なら薄い形式層が選好され、
    大きい（t > 5）なら厚い形式層が選好される。べきは重みの選択に帰着する。 -/
theorem preference_depends_on_weight (t : Int) :
    (t < 5 → scoreThick t < scoreThin t) ∧ (5 < t → scoreThin t < scoreThick t) := by
  have h := score_diff t
  constructor <;> intro ht <;> omega

/-- 証人：両端での選好の反転 -/
theorem preference_flips_witness :
    scoreThick 0 < scoreThin 0 ∧ scoreThin 10 < scoreThick 10 := by
  unfold scoreThin scoreThick
  omega

#print axioms score_diff
#print axioms preference_depends_on_weight
#print axioms preference_flips_witness

/- ============================================================
   主張3「パラメータが少ないうちは規則でなんとでもなるが、意味を行列の
   多次元表現に持たせないとエキスパートシステムの焼き直しになる」
   提案定義：
   - 規則系 := n個の二値特徴の組合せ（2^n通り）を、組合せごとに規則で覆う方式。
     規則k個が覆える組合せは最大k通り（1規則1組合せの最悪ケースのモデル）。
   - 焼き直し := 意味の表現がこの表方式のままで、組合せ爆発に直面すること。
   示すのはスケーリングの核。行列表現の側が効くのは「意味に低次元構造がある」
   という前提の下であり、その前提はここでは証明せず明示する。
   ============================================================ -/

theorem one_le_pow_two : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have ih := one_le_pow_two n
      rw [Nat.pow_succ]
      omega

theorem pow_two_gt : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := pow_two_gt n
      have h1 := one_le_pow_two n
      rw [Nat.pow_succ]
      omega

/-- 固定した規則数kでは、特徴数nを増やすと被覆率 k / 2^n は任意に小さくなる
    （交叉乗算の形：任意のmについて m * k < 2^n となるnがある）。 -/
theorem rule_coverage_vanishes (k m : Nat) : ∃ n : Nat, m * k < 2 ^ n :=
  ⟨m * k, pow_two_gt (m * k)⟩

/-- 小さい側の regime：特徴10個なら組合せは1024通りで、表は現実的。
    「パラメータが少ないうちはなんとでもなる」は同じ式の小さい側。 -/
theorem small_regime_witness : 2 ^ 10 = 1024 := by decide

#print axioms pow_two_gt
#print axioms rule_coverage_vanishes
#print axioms small_regime_witness

/- ============================================================
   主張4「法律形式化でLeanにより証明済みの中核は参照グラフであって、
   法律の意味ではない」（経験的主張）
   モデル化できる核：
   - 参照グラフ := 条文の集合と参照（from, to）のリスト。
     「参照先が存在する」は計算で検査できる（decide可能）。
   - 法律の意味 := 条文への意味解釈の割り当て。参照グラフの定理は
     解釈を一切拘束しない（同じコーパスに異なる解釈が両立する）。
   実在プロジェクト（Lexifina、jp-law-lean）についての部分は報告への依存として残る。
   ============================================================ -/

structure Corpus where
  sections : List Nat
  refs : List (Nat × Nat)

/-- 参照先がすべて存在する、という構造的性質 -/
def refsValid (c : Corpus) : Prop := ∀ r ∈ c.refs, r.2 ∈ c.sections

/-- 構造的性質はブール検査で判定できる -/
def checkRefs (c : Corpus) : Bool := c.refs.all fun r => c.sections.contains r.2

theorem checkRefs_sound (c : Corpus) (h : checkRefs c = true) : refsValid c := by
  intro r hr
  unfold checkRefs at h
  have h2 := List.all_eq_true.mp h r hr
  exact List.contains_iff_mem.mp h2

/-- 証人：参照の壊れていないコーパスと、壊れたコーパス -/
def goodCorpus : Corpus := ⟨[1, 2, 3], [(1, 2), (2, 3)]⟩
def brokenCorpus : Corpus := ⟨[1, 2, 3], [(1, 99)]⟩

theorem goodCorpus_valid : refsValid goodCorpus :=
  checkRefs_sound goodCorpus (by decide)

theorem brokenCorpus_invalid : ¬ refsValid brokenCorpus := by
  intro h
  have h99 : (99 : Nat) ∈ [1, 2, 3] := h (1, 99) (by decide)
  exact (by decide : ¬ (99 : Nat) ∈ [1, 2, 3]) h99

/-- 意味解釈は参照グラフに拘束されない：
    どの条文についても、その条文の意味で食い違う解釈の組が存在し、
    コーパス（参照グラフ）はそのままである。 -/
theorem meaning_underdetermined (c : Corpus) (s : Nat) (_hs : s ∈ c.sections) :
    ∃ i1 i2 : Nat → Nat, i1 s ≠ i2 s :=
  ⟨fun _ => 0, fun x => if x = s then 1 else 0, by simp⟩

#print axioms checkRefs_sound
#print axioms goodCorpus_valid
#print axioms brokenCorpus_invalid
#print axioms meaning_underdetermined

/- ============================================================
   主張5「整流器の仕事は条件の復元である」（メタ主張）
   循環論法の回避：GLOSSARYの整流器定義は中立な「変換する層」なので、
   この主張は実質的主張として扱う。
   提案定義：
   - 完全な主張 := 発話内容＋条件。発話 := 条件を落とした射影。
   - 条件の復元（純粋な意味） := 発話だけから完全な主張を一意に戻すこと。
   示すのは、純粋な復元は不可能で、整流器は復元＋補完
   （定義ライブラリ・規約からの情報補給）であること。
   ============================================================ -/

structure FullClaim where
  statement : Nat
  conditions : Nat

/-- 発話：条件を落とす射影 -/
def speak (f : FullClaim) : Nat := f.statement

/-- 証人：同じ発話で条件の違う完全な主張の組 -/
theorem speak_many_to_one : ∃ f g : FullClaim, f ≠ g ∧ speak f = speak g :=
  ⟨⟨42, 1⟩, ⟨42, 2⟩, by
    intro h
    have h2 := congrArg FullClaim.conditions h
    dsimp only at h2
    omega, rfl⟩

/-- 純粋な復元は不可能：発話だけを入力とする復元関数は存在しない。 -/
theorem no_pure_restoration :
    ¬ ∃ restore : Nat → FullClaim, ∀ f : FullClaim, restore (speak f) = f := by
  rintro ⟨restore, h⟩
  obtain ⟨f, g, hne, hsp⟩ := speak_many_to_one
  apply hne
  have h1 := h f
  have h2 := h g
  rw [hsp] at h1
  rw [← h1, h2]

/-- 補完があれば復元できる：定義ライブラリ（発話→条件の対応）が
    当該主張の条件と一致していれば、復元は成功する。
    整流器の仕事は、発話にない情報をライブラリから補うことにある。 -/
def restoreWith (glossary : Nat → Nat) (s : Nat) : FullClaim :=
  ⟨s, glossary s⟩

theorem restoration_with_supplementation (glossary : Nat → Nat) (f : FullClaim)
    (h : glossary f.statement = f.conditions) :
    restoreWith glossary (speak f) = f := by
  cases f with
  | mk s c => simp [restoreWith, speak, h]

#print axioms speak_many_to_one
#print axioms no_pure_restoration
#print axioms restoration_with_supplementation
