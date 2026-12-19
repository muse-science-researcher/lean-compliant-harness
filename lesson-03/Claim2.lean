set_option autoImplicit false

/- 主張2：「すべての自然数は、素数の積として表せる」
   端のケース（0と1）と空積の規約で真偽が割れるため、読みごとに判定する。
   素数の定義は主張1の定義A（現代の標準）を採用し、明示する。 -/

def PrimeA (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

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

theorem primeA_two : PrimeA 2 := ⟨by omega, dvd_two⟩
theorem primeA_three : PrimeA 3 := ⟨by omega, dvd_three⟩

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

theorem prod_ge_two : ∀ l : List Nat, l ≠ [] → (∀ p ∈ l, PrimeA p) → 2 ≤ l.prod
  | [], hne, _ => absurd rfl hne
  | p :: l, _, h => by
      have hp : PrimeA p := h p (by simp)
      have hl : 1 ≤ l.prod :=
        prod_pos l (fun q hq => by have := (h q (List.mem_cons_of_mem p hq)).1; omega)
      have := Nat.mul_le_mul hp.1 hl
      simpa using this

-- 読みA：空積を認めない（非空リスト）、定義域は全自然数。n=1 が反例。
theorem readingA_refuted :
    ¬ ∀ n : Nat, ∃ l : List Nat, l ≠ [] ∧ (∀ p ∈ l, PrimeA p) ∧ l.prod = n := by
  intro h
  obtain ⟨l, hne, hprime, hprod⟩ := h 1
  have := prod_ge_two l hne hprime
  omega

-- 読みB：空積（=1）を認める、定義域は全自然数。n=0 が反例（積は常に1以上）。
theorem readingB_refuted :
    ¬ ∀ n : Nat, ∃ l : List Nat, (∀ p ∈ l, PrimeA p) ∧ l.prod = n := by
  intro h
  obtain ⟨l, hprime, hprod⟩ := h 0
  have := prod_pos l (fun q hq => by have := (hprime q hq).1; omega)
  omega

-- 補題：2以上の自然数は素数の約数を持つ（上限に関する帰納法）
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

-- 読みC：空積を認め、定義域は1以上。素因数分解の存在として証明する。
theorem factorization : ∀ N n : Nat, n ≤ N → 1 ≤ n →
    ∃ l : List Nat, (∀ p ∈ l, PrimeA p) ∧ l.prod = n := by
  intro N
  induction N with
  | zero => intro n hnN hn1; omega
  | succ N ih =>
      intro n hnN hn1
      by_cases hn_eq : n = 1
      · exact ⟨[], fun p hp => by simp at hp, by simp [hn_eq]⟩
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨p, hp, m, hm⟩ := prime_divisor (N + 1) n hnN hn2
        have hm1 : 1 ≤ m := by
          by_cases hm0 : m = 0
          · subst hm0
            simp at hm
            omega
          · omega
        have hmlt : m < n := by
          have h2m : 2 * m ≤ p * m := Nat.mul_le_mul hp.1 (Nat.le_refl m)
          omega
        obtain ⟨l, hl_prime, hl_prod⟩ := ih m (by omega) hm1
        refine ⟨p :: l, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · exact hl_prime q hq
        · show p * l.prod = n
          rw [hl_prod]
          exact hm.symm

theorem readingC_proved :
    ∀ n : Nat, 1 ≤ n → ∃ l : List Nat, (∀ p ∈ l, PrimeA p) ∧ l.prod = n :=
  fun n hn => factorization n n (Nat.le_refl n) hn

-- 読みD：空積を認めず、定義域は2以上。空積の規約が効くのは n=1 のみであることの確認。
theorem readingD_proved :
    ∀ n : Nat, 2 ≤ n → ∃ l : List Nat, l ≠ [] ∧ (∀ p ∈ l, PrimeA p) ∧ l.prod = n := by
  intro n hn
  obtain ⟨l, hl_prime, hl_prod⟩ := readingC_proved n (by omega)
  cases l with
  | nil => simp at hl_prod; omega
  | cons p l => exact ⟨p :: l, by simp, hl_prime, hl_prod⟩

-- 証人の例：12 = 2 * 2 * 3
theorem factorization_example :
    ∃ l : List Nat, (∀ p ∈ l, PrimeA p) ∧ l.prod = 12 := by
  refine ⟨[2, 2, 3], ?_, by decide⟩
  intro p hp
  simp at hp
  rcases hp with rfl | rfl
  · exact primeA_two
  · exact primeA_three

#print axioms readingA_refuted
#print axioms readingB_refuted
#print axioms readingC_proved
#print axioms readingD_proved
