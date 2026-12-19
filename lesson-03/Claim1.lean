set_option autoImplicit false

/- 主張1：「1は素数である」
   「素数」の定義が係争中なので、定義をパラメータとして外に出し、定義ごとに判定する。 -/

/-- 定義A（現代の標準）：2以上で、約数が1と自分自身のみ。 -/
def PrimeA (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- 定義B（素朴な言い換え）：「1と自分自身でしか割れない」。2以上という条件を落としたもの。 -/
def PrimeB (p : Nat) : Prop := ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- 定義C（約数がちょうど2つ）：1とpが相異なる約数で、他に約数がない。 -/
def PrimeC (p : Nat) : Prop := 1 ≠ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

-- 補助：2の約数、3の約数の列挙
theorem dvd_two : ∀ m : Nat, m ∣ 2 → m = 1 ∨ m = 2 := by
  intro m hm
  have hle : m ≤ 2 := Nat.le_of_dvd (by omega) hm
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact absurd hm (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem dvd_three : ∀ m : Nat, m ∣ 3 → m = 1 ∨ m = 3 := by
  intro m hm
  have hle : m ≤ 3 := Nat.le_of_dvd (by omega) hm
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact absurd hm (by decide)
  · exact Or.inl rfl
  · exact absurd hm (by decide)
  · exact Or.inr rfl

-- 定義の証人（定義が空でないこと）
theorem primeA_two : PrimeA 2 := ⟨by omega, dvd_two⟩
theorem primeB_two : PrimeB 2 := dvd_two
theorem primeC_two : PrimeC 2 := ⟨by omega, dvd_two⟩
theorem primeB_three : PrimeB 3 := dvd_three

-- 定義Aのもとでは反証される
theorem claim1_under_A : ¬ PrimeA 1 := by
  intro h
  have h2 := h.1
  omega

-- 定義Bのもとでは証明される
theorem claim1_under_B : PrimeB 1 := by
  intro m hm
  exact Or.inl (Nat.eq_one_of_dvd_one hm)

-- 定義Cのもとでは反証される
theorem claim1_under_C : ¬ PrimeC 1 := by
  intro h
  exact h.1 rfl

-- 境界確認：定義Bでも0は素数にならない（2が0を割る）
theorem not_primeB_zero : ¬ PrimeB 0 := by
  intro h
  have := h 2 (by decide)
  omega

-- 1を素数に含める（定義B）と素因数分解の一意性が壊れることの実演：
-- [2,3] と [1,2,3] はどちらも定義Bの素数だけからなり、積はどちらも6だが、リストとして異なる。
theorem nonuniqueness_under_B :
    [2, 3].prod = [1, 2, 3].prod ∧ [2, 3] ≠ [1, 2, 3]
    ∧ (∀ p ∈ [2, 3], PrimeB p) ∧ (∀ p ∈ [1, 2, 3], PrimeB p) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact primeB_two
    · exact primeB_three
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl
    · exact claim1_under_B
    · exact primeB_two
    · exact primeB_three

#print axioms claim1_under_A
#print axioms claim1_under_B
#print axioms claim1_under_C
#print axioms nonuniqueness_under_B
