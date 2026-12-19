set_option autoImplicit false

/-- 読みA：体系内部への素朴な形式化。
    証明できるが空虚であり、健全性については無内容である。 -/
theorem claim4_vacuous : ∀ P : Prop, P → P :=
  fun _ h => h

/-- 読みCの実演：公理を一つ足せば、偽の主張も sorry なしで「証明」できる。
    すなわち「証明できる」は公理集合に相対的であり、
    #print axioms がその依存を開示する。badAxiom は非標準公理として名前で開示する。 -/
axiom badAxiom : False

theorem false_from_bad_axiom : 1 = 2 :=
  badAxiom.elim

/-- 標準の体系では 1 = 2 の否定が証明できる。
    ゆえに 1 = 2 が標準公理のみで証明できるなら体系は矛盾する。
    健全性の主張は、無矛盾性の前提と表裏である。 -/
theorem not_one_eq_two : ¬ (1 = 2) := by omega

#print axioms claim4_vacuous
#print axioms false_from_bad_axiom
#print axioms not_one_eq_two
