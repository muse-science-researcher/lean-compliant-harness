set_option autoImplicit false

-- 第1パス試行：会話の主張をそのまま形式化しようとすると何が起きるか。
-- このファイルは意図的に失敗する。未定義語が unknown identifier として現れることの捕捉が目的。

-- 主張1：発想とハルシネーションは生まれた時点の内容では区別できない
theorem claim1 : ¬ DistinguishableAtBirth Idea Hallucination := by sorry

-- 主張2：負債会計は新しい予想の負債が古い負債と同等かどうかを判定できる
theorem claim2 : DebtAccountingDecidesEquivalence := by sorry

-- 主張3：生徒の中心技能は曖昧さをラベル付きの分岐に変えることである
theorem claim3 : CentralSkill Student BranchingAmbiguity := by sorry

-- 主張4：整流器の調整は定義の語彙が増えるほど割に合うようになる
theorem claim4 : RectifierPaysOffMoreWithVocabulary := by sorry

-- 主張5：検証ハーネスがあれば古いモデルにも活躍の場が与えられる
theorem claim5 : VerificationHarness → HasRole OldModel := by sorry
