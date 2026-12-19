set_option autoImplicit false

namespace Lesson12

/-!
レッスン12：改訂後論文の新規主張のうち、形式化可能な核だけを扱う。

ここで証明するのは、有限標本からの一般化の限界、監査記録が保持する情報、
既知集合にないことと全体にないことの区別である。アブレーションの実測値や
関連研究の書誌的事実そのものは Lean の定理にはならない。
-/

/-- 有限個の観測条件で一致しても、その外側の挙動は決まらない。
    `f` と `g` は最初の12条件では一致するが、13番目で異なる。 -/
theorem finite_sample_does_not_determine_universal :
    ∃ f g : Nat → Bool,
      (∀ n, n < 12 → f n = g n) ∧ f 12 ≠ g 12 := by
  refine ⟨fun _ => true, fun n => decide (n ≠ 12), ?_, ?_⟩
  · intro n hn
    simp [Nat.ne_of_lt hn]
  · simp

/-- 同じ有限標本で「契約による正しさの上乗せなし」が観測されても、
    未観測条件で上乗せがある世界とない世界の両方が両立する。 -/
theorem no_increment_on_sample_not_universal :
    ∃ increment : Nat → Bool,
      (∀ n, n < 12 → increment n = false) ∧ increment 12 = true := by
  exact ⟨fun n => decide (n = 12), by intro n hn; simp [Nat.ne_of_lt hn], by simp⟩

/-- 負債の種類。レッスン11で区別された下位分類を最小限に表す。 -/
inductive DebtKind where
  | knownTheoremUnformalized
  | openProblem
  | unverifiedReasoning
  deriving DecidableEq, Repr

/-- 判定だけでなく、監査に使う付随情報を保持する記録。 -/
structure AuditRecord where
  verdictCorrect : Bool
  debtKind : DebtKind
  branchCount : Nat
  evidenceChecked : Bool
  ledgerEntries : Nat
  deriving DecidableEq, Repr

/-- 証人：判定は正しいが、既知定理の未形式化を負債として保持する記録。 -/
def knownTheoremDebtRecord : AuditRecord where
  verdictCorrect := true
  debtKind := DebtKind.knownTheoremUnformalized
  branchCount := 1
  evidenceChecked := true
  ledgerEntries := 1

/-- 証人：判定は同じく正しいが、未解決問題を負債として保持する記録。 -/
def openProblemDebtRecord : AuditRecord where
  verdictCorrect := true
  debtKind := DebtKind.openProblem
  branchCount := 2
  evidenceChecked := true
  ledgerEntries := 1

/-- 証人：判定とラベル規律はあっても、機械証拠がない記録。 -/
def unverifiedRecord : AuditRecord where
  verdictCorrect := true
  debtKind := DebtKind.unverifiedReasoning
  branchCount := 1
  evidenceChecked := false
  ledgerEntries := 1

theorem debt_kinds_are_distinct :
    DebtKind.knownTheoremUnformalized ≠ DebtKind.openProblem := by
  decide

theorem same_verdict_different_debt_kind :
    knownTheoremDebtRecord.verdictCorrect = openProblemDebtRecord.verdictCorrect ∧
    knownTheoremDebtRecord.debtKind ≠ openProblemDebtRecord.debtKind := by
  decide

/-- 判定の正しさだけからは負債の種類を復元できない。
    したがって、監査記録の付随フィールドは判定結果以上の情報を保持しうる。 -/
theorem debt_kind_not_recoverable_from_verdict :
    ¬ ∃ recover : Bool → DebtKind,
      ∀ r : AuditRecord, recover r.verdictCorrect = r.debtKind := by
  rintro ⟨recover, hrecover⟩
  have h1 := hrecover knownTheoremDebtRecord
  have h2 := hrecover openProblemDebtRecord
  simp [knownTheoremDebtRecord, openProblemDebtRecord] at h1 h2
  exact debt_kinds_are_distinct (h1.symm.trans h2)

/-- 判定の正しさだけからは、機械証拠があったかどうかも復元できない。 -/
theorem evidence_not_recoverable_from_verdict :
    ¬ ∃ recover : Bool → Bool,
      ∀ r : AuditRecord, recover r.verdictCorrect = r.evidenceChecked := by
  rintro ⟨recover, hrecover⟩
  have h1 := hrecover knownTheoremDebtRecord
  have h2 := hrecover unverifiedRecord
  simp [knownTheoremDebtRecord, unverifiedRecord] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- 記録フィールドが公開・保存されていれば、第三者は少なくとも
    負債種類の違いを機械的に区別できる。公開性と真正性は別前提である。 -/
theorem audit_fields_distinguish_records :
    knownTheoremDebtRecord ≠ openProblemDebtRecord := by
  decide

/-- 既知の文献集合に該当例がないことは、文献全体に該当例がないことを含意しない。
    新規性・差分の主張には、探索範囲と網羅性の前提が別に必要である。 -/
theorem absence_in_known_set_not_absence_everywhere :
    ∃ (known : List Bool) (hasBundle : Bool → Prop),
      (∀ x ∈ known, ¬ hasBundle x) ∧ ∃ x, hasBundle x := by
  exact ⟨[], fun x => x = true, by simp, true, rfl⟩

/-- 規律の束を特徴の連言として表すための最小モデル。 -/
structure DisciplineBundle where
  keepsDebtState : Bool
  tracksDebtEquivalence : Bool
  decomposesResidual : Bool
  measuresGlossaryReuse : Bool
  appliesToSelf : Bool
  deriving DecidableEq, Repr

/-- 本稿が主張する束の証人。特徴が実際に満たされるかは経験的・記述的残差である。 -/
def claimedBundle : DisciplineBundle where
  keepsDebtState := true
  tracksDebtEquivalence := true
  decomposesResidual := true
  measuresGlossaryReuse := true
  appliesToSelf := true

theorem claimed_bundle_has_all_features :
    claimedBundle.keepsDebtState = true ∧
    claimedBundle.tracksDebtEquivalence = true ∧
    claimedBundle.decomposesResidual = true ∧
    claimedBundle.measuresGlossaryReuse = true ∧
    claimedBundle.appliesToSelf = true := by
  decide

/-- 一つでも Lean 実行を含まない成果物があれば、
    「全成果物が Lean 実行を含む」という文字通りの主張は成り立たない。 -/
theorem one_nonlean_artifact_refutes_all_lean {Artifact : Type}
    (hasLeanExecution : Artifact → Prop)
    (a : Artifact) (ha : ¬ hasLeanExecution a) :
    ¬ ∀ x, hasLeanExecution x := by
  intro hall
  exact ha (hall a)

/-- 同値証明が供給された場合に限れば、負債の返済は移転する。
    同値証明が得られない場合に前線拡大と言い換えを区別できることは含まない。 -/
theorem repayment_transfers {p q : Prop} (h : p ↔ q) : p → q :=
  h.mp

#print axioms finite_sample_does_not_determine_universal
#print axioms no_increment_on_sample_not_universal
#print axioms debt_kinds_are_distinct
#print axioms same_verdict_different_debt_kind
#print axioms debt_kind_not_recoverable_from_verdict
#print axioms evidence_not_recoverable_from_verdict
#print axioms audit_fields_distinguish_records
#print axioms absence_in_known_set_not_absence_everywhere
#print axioms claimed_bundle_has_all_features
#print axioms one_nonlean_artifact_refutes_all_lean
#print axioms repayment_transfers

end Lesson12
