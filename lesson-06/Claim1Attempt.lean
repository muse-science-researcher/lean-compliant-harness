set_option autoImplicit false

-- 主張1「この実験室の生徒は優秀である」をそのまま形式化しようとした試み。
-- 意図的に失敗するファイル。未定義の述語と指示対象がエラーとして現れることを確認する。
theorem claim1 : Excellent Student := by
  sorry
