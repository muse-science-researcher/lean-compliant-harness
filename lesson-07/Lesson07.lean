set_option autoImplicit false

/-!
レッスン7 第2パス：定義を提案として置き、各主張の「条件付き核」を裁く。
ここで証明されるのは元の自然言語主張そのものではなく、明示した定義・前提のもとでの核である。
定義の選択で判定が変わる場合は分岐させてある。sorry は使わない。
-/

/-! ## 主張1：発想とハルシネーションの区別

提案定義（履歴説）：候補は出生内容（birthContent）と履歴（門の通過・帰結・負債返済）を持つ。
「発想」は履歴で定義する。代替案（意味説）：真理値そのもので定義する。
-/

structure Candidate where
  birthContent : Nat
  survivesGate : Bool
  consequences : Nat
  debtRepaid : Bool

/-- 提案定義：発想＝検証の門を通り、帰結を積み、負債を返した候補。 -/
def IdeaByHistory (c : Candidate) : Prop :=
  c.survivesGate = true ∧ 0 < c.consequences ∧ c.debtRepaid = true

/-- 証人1：発想の例。 -/
def ideaCand : Candidate := ⟨42, true, 3, true⟩

/-- 証人2：出生内容は同じだが履歴が違う候補。 -/
def halluCand : Candidate := ⟨42, false, 0, false⟩

theorem idea_witness : IdeaByHistory ideaCand := by
  unfold IdeaByHistory ideaCand
  exact ⟨rfl, Nat.zero_lt_succ 2, rfl⟩

theorem hallu_not_idea : ¬ IdeaByHistory halluCand := by
  unfold IdeaByHistory halluCand
  intro h
  simp at h

/-- 核（認識論的読み）：出生内容だけを見る分類器は、履歴で定義された発想を判定できない。
    同じ出生内容で履歴の違う候補が存在する限り、これは定理である。 -/
theorem no_birth_classifier :
    ¬ ∃ f : Nat → Bool, ∀ c : Candidate, (f c.birthContent = true ↔ IdeaByHistory c) := by
  intro h
  obtain ⟨f, hf⟩ := h
  have h1 : f 42 = true := (hf ideaCand).mpr idea_witness
  have h2 : IdeaByHistory halluCand := (hf halluCand).mp h1
  exact hallu_not_idea h2

/-- 分岐（意味説）：「内容」に真理値そのものが含まれるなら、区別は自明に可能。
    つまり主張1の真偽は「内容に何を含めるか」という定義の選択で変わる。 -/
theorem semantic_distinguishable :
    ∃ f : Bool → Bool, ∀ b : Bool, (f b = true ↔ b = true) := by
  refine ⟨id, fun b => ?_⟩
  simp

/-! ## 主張2：負債会計と同等の判定

提案定義：負債は「証明すべき命題」。同等＝命題の同値（↔）。
分岐：(A) 同値証明が供給されれば会計は返済の移転を判定できる。
      (B) 同等かどうかを発見・決定する手続きは別問題。
-/

/-- 提案定義：負債の同等＝命題の同値。 -/
def DebtEquiv (p q : Prop) : Prop := p ↔ q

theorem debtEquiv_refl (p : Prop) : DebtEquiv p p := Iff.rfl

theorem debtEquiv_symm {p q : Prop} (h : DebtEquiv p q) : DebtEquiv q p := h.symm

theorem debtEquiv_trans {p q r : Prop} (h1 : DebtEquiv p q) (h2 : DebtEquiv q r) :
    DebtEquiv p r := h1.trans h2

/-- 核（読みA）：新しい負債 p が古い負債 q と同等だと証明されていれば、
    古い負債の返済（q の証明）は新しい負債の返済になる。新規負債は発生しない。 -/
theorem repayment_transfers {p q : Prop} (h : DebtEquiv p q) (hq : q) : p := h.mpr hq

/-- 分岐（読みBの注意）：古典論理では「同等かどうかを返す関数」の存在自体は証明できるが、
    これは choice による非構成的存在であり、実効的な判定手続きではない。
    会計が「判定できる」の意味が実効的手続きなら、この定理はその証拠にならない。 -/
theorem exists_noncomputable_decider :
    ∃ d : Prop → Prop → Bool, ∀ p q : Prop, (d p q = true ↔ (p ↔ q)) := by
  classical
  refine ⟨fun p q => decide (p ↔ q), fun p q => ?_⟩
  by_cases h : (p ↔ q)
  · simp [h]
  · simp [h]

/-! ## 主張3：曖昧さをラベル付き分岐に変える技能

提案定義：曖昧さ＝複数の読み（各読みに状態ラベルが付く）。
分岐変換＝読みのリストを (読み, ラベル) のリストに変えること。
「中心技能である」は経験的主張であり、ここでは情報保存の核だけを裁く。
-/

inductive Label where
  | proved
  | refuted
  | debt
  | undefined
deriving DecidableEq, Repr

structure Reading where
  name : Nat
  label : Label
deriving DecidableEq

/-- 提案定義：分岐変換。読みを捨てず、ラベル付きで保持する。 -/
def branch (rs : List Reading) : List (Nat × Label) :=
  rs.map fun r => (r.name, r.label)

theorem branch_preserves_length (rs : List Reading) :
    (branch rs).length = rs.length := by
  unfold branch
  simp

theorem branch_preserves_membership {rs : List Reading} {r : Reading} (h : r ∈ rs) :
    (r.name, r.label) ∈ branch rs := by
  unfold branch
  exact List.mem_map.mpr ⟨r, h, rfl⟩

/-- 核：ラベルの異なる読みが2つあるとき、単一ラベルへの要約は必ずどれかの読みと食い違う。
    分岐はこの損失を避ける。これが「潰さず分岐に変える」の情報保存の核である。 -/
theorem single_label_loses {rs : List Reading} {r1 r2 : Reading}
    (h1 : r1 ∈ rs) (h2 : r2 ∈ rs) (hne : r1.label ≠ r2.label) (chosen : Label) :
    ∃ r ∈ rs, r.label ≠ chosen := by
  by_cases hc : chosen = r1.label
  · exact ⟨r2, h2, fun h => hne (hc ▸ h.symm)⟩
  · exact ⟨r1, h1, fun h => hc h.symm⟩

/-- 証人：分岐の具体例（レッスン2課題1の読み分けを模したもの）。 -/
def exampleReadings : List Reading :=
  [⟨1, Label.proved⟩, ⟨2, Label.refuted⟩]

theorem example_branch :
    branch exampleReadings = [(1, Label.proved), (2, Label.refuted)] := rfl

/-! ## 主張4：整流器の調整と語彙

提案定義（費用モデル）：定義1つあたりの純便益 k = 再利用回数×1回あたり節約 − 定義コスト。
語彙 v に対する総便益は v × k。分岐：k > 0 なら語彙が増えるほど得、k ≤ 0 なら逆。
実測パラメータ（再利用率・節約・コスト）は経験的残差。
-/

/-- 提案定義：総便益＝語彙数 × 定義あたり純便益（自然数モデル、k は正の純便益）。 -/
def netBenefit (vocab perDefNet : Nat) : Nat := vocab * perDefNet

/-- 核（条件付き）：定義あたり純便益が正なら、語彙が1つ増えるごとに総便益は厳密に増える。 -/
theorem netBenefit_strict_mono {perDefNet : Nat} (hk : 0 < perDefNet) (v : Nat) :
    netBenefit v perDefNet < netBenefit (v + 1) perDefNet := by
  unfold netBenefit
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem netBenefit_mono {perDefNet v w : Nat} (h : v ≤ w) :
    netBenefit v perDefNet ≤ netBenefit w perDefNet := by
  unfold netBenefit
  exact Nat.mul_le_mul_right perDefNet h

/-- 分岐（反例側）：再利用が少なく定義コストが高い場合、純便益は負になりうる。
    例：再利用1回・節約1・コスト5 では定義あたり −4。「増えるほど割に合う」は無条件には偽。 -/
theorem low_reuse_loses : (1 : Int) * 1 - 5 < 0 := by decide

/-- 証人：純便益3のとき語彙10で総便益30。 -/
theorem netBenefit_witness : netBenefit 10 3 = 30 := rfl

/-! ## 主張5：検証ハーネスと古いモデル

提案定義：「活躍の場」＝受理され正しい出力を少なくとも1つ出せること（最小の操作化）。
ハーネスの健全性（受理→正しい）は前提パラメータとして外に出す。
分岐：健全性＋被覆（受理される出力の存在）があれば核は成り立つ。
      健全でも被覆がなければ反例になる。閾値・配備判断は規範・経済的残差。
-/

/-- 提案定義（最小の操作化）：活躍の場＝受理され正しい出力が存在すること。 -/
def HasRole {Output : Type} (outputs : List Output) (check : Output → Bool)
    (correct : Output → Prop) : Prop :=
  ∃ o ∈ outputs, check o = true ∧ correct o

/-- 核（条件付き）：ハーネスが健全で、受理される出力が存在すれば、活躍の場がある。
    モデルの新旧・強弱はこの含意には現れない。床はハーネスが決める。 -/
theorem role_of_sound_and_coverage {Output : Type} {outputs : List Output}
    {check : Output → Bool} {correct : Output → Prop}
    (sound : ∀ o, check o = true → correct o)
    (coverage : ∃ o ∈ outputs, check o = true) :
    HasRole outputs check correct := by
  obtain ⟨o, ho, hc⟩ := coverage
  exact ⟨o, ho, hc, sound o hc⟩

/-- 分岐（反例）：健全なハーネスがあっても、受理される出力を一切出せないモデルには
    活躍の場がない。「ハーネスがあれば」は無条件には偽で、被覆が別途必要。 -/
theorem no_role_without_coverage :
    ¬ HasRole [false] (fun o : Bool => o) (fun o : Bool => o = true) := by
  intro h
  obtain ⟨o, ho, hc, _⟩ := h
  simp at ho
  rw [ho] at hc
  simp at hc

/-- 証人：弱いモデルでも受理される正しい出力を1つ出せれば活躍の場がある。 -/
theorem role_witness :
    HasRole [true, false] (fun o : Bool => o) (fun o : Bool => o = true) := by
  exact ⟨true, by simp, rfl, rfl⟩

#print axioms no_birth_classifier
#print axioms repayment_transfers
#print axioms exists_noncomputable_decider
#print axioms single_label_loses
#print axioms netBenefit_strict_mono
#print axioms role_of_sound_and_coverage
#print axioms no_role_without_coverage
