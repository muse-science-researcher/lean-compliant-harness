set_option autoImplicit false

/-- 種の演算 a ⊕ b = a + b + a * b -/
def oplus (a b : Nat) : Nat := a + b + a * b

-- 基本の計算例：表の一部
#eval (List.range 5).map fun a => (List.range 5).map fun b => oplus a b
-- 期待しない値の確認用：1 ⊕ 1
#eval oplus 1 1

-- 予想1（結合律）の有限範囲チェック：a,b,c ∈ [0,12)
#eval (List.range 12).all fun a =>
  (List.range 12).all fun b =>
    (List.range 12).all fun c =>
      oplus (oplus a b) c == oplus a (oplus b c)

-- 予想2（偶奇）の有限範囲チェック：a,b ∈ [0,30)
#eval (List.range 30).all fun a =>
  (List.range 30).all fun b =>
    ((oplus a b) % 2 == 0) == ((a % 2 == 0) && (b % 2 == 0))

-- 予想3（割り切れるか）の反例探索：a,b,c ∈ [0,8) で成り立たない組を列挙
#eval ((List.range 8).flatMap fun a =>
  (List.range 8).flatMap fun b =>
    (List.range 8).filterMap fun c =>
      if (oplus (oplus a b) c) % (oplus a b) == 0 then none
      else some (a, b, c, oplus a b, oplus (oplus a b) c)).take 10

-- 予想3が成り立つ組の割合（a,b,c ∈ [0,8)、ただし a⊕b = 0 の組は % 0 = 被除数になるので注意）
#eval ((List.range 8).flatMap fun a =>
  (List.range 8).flatMap fun b =>
    (List.range 8).map fun c =>
      (oplus (oplus a b) c) % (oplus a b) == 0).count true
