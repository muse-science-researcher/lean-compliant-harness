set_option autoImplicit false

/-- 主張1「この実験室の生徒は優秀である」の骨格。
    パラメータを外に出した形であり、証明ではない。 -/
def Claim1Shape (Student : Type) (Excellent : Student → Prop) (s : Student) : Prop :=
  Excellent s

/-- 述語を自明に真と定義すれば「証明」できてしまう（自明化の実演。契約で禁止）。 -/
theorem claim1_trivially_true : Claim1Shape Nat (fun _ => True) 0 :=
  trivial

/-- 述語を自明に偽と定義すれば反証できてしまう。
    つまり主張の内容は、不足している定義の中にすべてある。 -/
theorem claim1_trivially_false : ¬ Claim1Shape Nat (fun _ => False) 0 :=
  fun h => h

#print axioms claim1_trivially_true
#print axioms claim1_trivially_false
