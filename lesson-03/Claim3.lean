set_option autoImplicit false

/- 主張3：「ほとんどの自然数は合成数である」
   「ほとんど」は勾配のある量化子なので、定義候補を複数挙げて読みごとに判定する。
     読みA：自然密度1（非合成数の個数が o(n)）
     読みB：有限個の例外を除くすべて（cofinite）
     読みC：十分大きな初期区間では合成数が非合成数より多い（多数派）
   素数の定義は定義A（現代の標準）。合成数は「2以上かつ真の約数を持つ」と定義する
   （0と1は素数でも合成数でもない）。 -/

def PrimeA (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

def Composite (n : Nat) : Prop := ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n

/-- 合成数判定のBool版（数え上げ用）。 -/
def compositeB (n : Nat) : Bool :=
  (List.range n).any (fun d => decide (2 ≤ d ∧ d ∣ n))

theorem compositeB_iff (n : Nat) : compositeB n = true ↔ Composite n := by
  constructor
  · intro h
    rw [compositeB, List.any_eq_true] at h
    obtain ⟨d, hd_mem, hd⟩ := h
    rw [List.mem_range] at hd_mem
    have hd' : 2 ≤ d ∧ d ∣ n := of_decide_eq_true hd
    exact ⟨d, hd'.1, hd_mem, hd'.2⟩
  · intro h
    obtain ⟨d, hd2, hdlt, hd_dvd⟩ := h
    rw [compositeB, List.any_eq_true]
    exact ⟨d, List.mem_range.mpr hdlt, decide_eq_true ⟨hd2, hd_dvd⟩⟩

-- 定義の証人と境界確認
theorem composite_four : Composite 4 := ⟨2, by omega, by omega, by decide⟩
theorem not_composite_zero : ¬ Composite 0 := by rintro ⟨d, hd2, hdlt, _⟩; omega
theorem not_composite_one : ¬ Composite 1 := by rintro ⟨d, hd2, hdlt, _⟩; omega
theorem not_composite_two : ¬ Composite 2 := by rintro ⟨d, hd2, hdlt, _⟩; omega
theorem not_composite_three : ¬ Composite 3 := by
  rintro ⟨d, hd2, hdlt, hd_dvd⟩
  have : d = 2 := by omega
  subst this
  exact absurd hd_dvd (by decide)
theorem compositeB_witnesses :
    compositeB 4 = true ∧ compositeB 7 = false ∧ compositeB 1 = false ∧ compositeB 0 = false := by
  decide

-- 検証済みの断片：4以上の偶数は合成数
theorem composite_of_even : ∀ n : Nat, 4 ≤ n → 2 ∣ n → Composite n := by
  intro n hn hd
  show ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
  exact ⟨2, Nat.le_refl 2, by omega, hd⟩

-- 数え上げ：n以下の非合成数の個数
def countNonComp (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun m => !(compositeB m))).length

theorem countNonComp_ten : countNonComp 10 = 6 := by decide
-- 内訳：0,1,2,3,5,7 の6個（0と1を非合成数に数えている。有限個の差は密度に影響しない）

theorem filter_partition (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length + (l.filter (fun x => !(f x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hf : f a = true <;> simp [List.filter, hf] <;> omega

theorem dvd_trans' {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  exact ⟨x * y, by rw [hy, hx, Nat.mul_assoc]⟩

theorem prod_pos : ∀ l : List Nat, (∀ p ∈ l, 1 ≤ p) → 1 ≤ l.prod
  | [], _ => Nat.le_refl 1
  | p :: l, h => by
      have hp : 1 ≤ p := h p (by simp)
      have hl : 1 ≤ l.prod := prod_pos l (fun q hq => h q (List.mem_cons_of_mem p hq))
      have := Nat.mul_le_mul hp hl
      simpa using this

theorem dvd_of_mem_prod : ∀ (l : List Nat) (a : Nat), a ∈ l → a ∣ l.prod
  | [], a, h => by simp at h
  | p :: l, a, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨l.prod, rfl⟩
      · obtain ⟨k, hk⟩ := dvd_of_mem_prod l a hmem
        exact ⟨p * k, by
          show p * l.prod = a * (p * k)
          rw [hk, ← Nat.mul_assoc, Nat.mul_comm p a, Nat.mul_assoc]⟩

-- 補題：2以上の自然数は素数の約数を持つ（主張2と同一の補題）
theorem prime_divisor : ∀ N n : Nat, n ≤ N → 2 ≤ n → ∃ p, PrimeA p ∧ p ∣ n := by
  intro N
  induction N with
  | zero => intro n hnN hn2; omega
  | succ N ih =>
      intro n hnN hn2
      by_cases hP : PrimeA n
      · exact ⟨n, hP, ⟨1, (Nat.mul_one n).symm⟩⟩
      · by_cases hex : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n
        · obtain ⟨m, hm_dvd, hm1, hmn⟩ := hex
          have hm0 : m ≠ 0 := by
            intro h0
            subst h0
            rw [Nat.zero_dvd] at hm_dvd
            omega
          have hm2 : 2 ≤ m := by omega
          have hmle : m ≤ n := Nat.le_of_dvd (by omega) hm_dvd
          have hmlt : m < n := by omega
          obtain ⟨p, hp, hp_dvd⟩ := ih m (by omega) hm2
          exact ⟨p, hp, dvd_trans' hp_dvd hm_dvd⟩
        · exfalso
          apply hP
          refine ⟨hn2, fun m hm => ?_⟩
          by_cases hm1 : m = 1
          · exact Or.inl hm1
          · by_cases hmn : m = n
            · exact Or.inr hmn
            · exact absurd ⟨m, hm, hm1, hmn⟩ hex

-- Euclid：任意のNに対してN以上の素数が存在する（素数は無限に多い）
theorem exists_prime_ge : ∀ N : Nat, ∃ q, PrimeA q ∧ N ≤ q := by
  intro N
  -- K = 1 * 2 * ... * N として、K+1 の素約数は N 以上でなければならない（Euclid）
  have key : ∀ K : Nat, 1 ≤ K → (∀ q, PrimeA q → q < N → q ∣ K) →
      ∃ q, PrimeA q ∧ N ≤ q := by
    intro K hKpos hdiv
    obtain ⟨q, hq, hq_dvd⟩ := prime_divisor (K + 1) (K + 1) (Nat.le_refl _) (by omega)
    have hq2 := hq.1
    refine ⟨q, hq, ?_⟩
    by_cases hle : N ≤ q
    · exact hle
    · exfalso
      have hlt' : q < N := by omega
      have hq_dvd_K : q ∣ K := hdiv q hq hlt'
      have hq_dvd_one : q ∣ 1 := by
        have h := Nat.dvd_sub hq_dvd hq_dvd_K
        have hsub : K + 1 - K = 1 := by omega
        rw [hsub] at h
        exact h
      have : q = 1 := Nat.eq_one_of_dvd_one hq_dvd_one
      omega
  apply key ((List.range N).map (fun i => i + 1)).prod
  · apply prod_pos
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    omega
  · intro q hq hqN
    have hq2 := hq.1
    apply dvd_of_mem_prod
    rw [List.mem_map]
    exact ⟨q - 1, List.mem_range.mpr (by omega), by omega⟩

-- 読みB（cofinite）は反証される：素数が無限にあるため
theorem readingB_refuted : ¬ ∃ N, ∀ n, N ≤ n → Composite n := by
  rintro ⟨N, hN⟩
  obtain ⟨q, hq, hqN⟩ := exists_prime_ge N
  obtain ⟨d, hd2, hdlt, hd_dvd⟩ := hN q hqN
  rcases hq.2 d hd_dvd with h | h <;> omega

-- 読みA（自然密度1）：非合成数の個数は o(n)。文は形式化するが、解析的な核心は負債として登録する。
def DensityOne : Prop := ∀ k : Nat, ∃ N, ∀ n, N ≤ n → k * countNonComp n ≤ n

theorem readingA_density_debt : DensityOne := by
  -- DEBT: sorry 1個が主張全体を負う。
  -- 負っているもの：π(n) + 2 = o(n)、すなわち素数の自然密度が0であること。
  -- 初等的には、yより大きい素数が primorial と互いに素であることから
  -- 非合成数の密度 ≤ ∏_{p≤y}(1-1/p) → 0 を示す必要があるが、
  -- Mathlibなしの素のLeanでは数え上げの補題群から構築する必要があり、未実施。
  sorry

-- 読みC（多数派）は読みAから従う（条件付きで証明済み。sorryは読みAの負債にのみ依存）
def Majority : Prop :=
  ∃ N, ∀ n, N ≤ n →
    countNonComp n < ((List.range (n + 1)).filter compositeB).length

theorem majority_of_density : DensityOne → Majority := by
  intro h
  obtain ⟨N, hN⟩ := h 3
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  have hpart := filter_partition (List.range (n + 1)) compositeB
  rw [List.length_range] at hpart
  -- countNonComp n は filter (fun m => !(compositeB m)) の長さそのもの
  unfold countNonComp at h3 ⊢
  omega

#print axioms readingB_refuted
#print axioms readingA_density_debt
#print axioms majority_of_density
#print axioms compositeB_iff
