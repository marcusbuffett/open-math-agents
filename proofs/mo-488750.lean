import OMAStatements.S_mo_488750

open OMA.S_mo_488750
open scoped BigOperators

open Finset

private theorem pow_card_le_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  have hf := h.1.factorization_pos_of_dvd hn h.2.1
  omega

private theorem sum_divisors_bound (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) ≤ N * (1 + Real.log N) := by
  let s := Icc 1 N
  have hdiv (n : ℕ) (hn : n ∈ s) : n.divisors = s.filter fun d => d ∣ n := by
    ext d
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    rw [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hn0,
      (Nat.le_of_dvd hn0 h).trans (mem_Icc.mp hn).2⟩, h⟩,
      fun ⟨_, h⟩ => ⟨h, hn0.ne'⟩⟩
  have hcount (d : ℕ) (hd : d ∈ s) :
      ((s.filter fun n => d ∣ n).card : ℝ) ≤ (N : ℝ) / d := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hinj : (s.filter fun n => d ∣ n).card ≤ (Icc 1 (N / d)).card := by
      apply card_le_card_of_injOn (fun n => n / d)
      · intro n hn
        obtain ⟨hns, hdvd⟩ := mem_filter.mp hn
        apply mem_Icc.mpr
        constructor
        · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hns).1 hdvd) hd0
        · exact Nat.div_le_div_right (mem_Icc.mp hns).2
      · intro a ha b hb he
        calc
          a = a / d * d := (Nat.div_mul_cancel (mem_filter.mp ha).2).symm
          _ = b / d * d := congrArg (· * d) he
          _ = b := Nat.div_mul_cancel (mem_filter.mp hb).2
    simp [Nat.card_Icc] at hinj
    calc
      _ ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hinj
      _ ≤ _ := (le_div_iff₀ (by exact_mod_cast hd0)).2 (by
        exact_mod_cast Nat.div_mul_le_self N d)
  have hswap : (∑ n ∈ s, (n.divisors.card : ℝ)) =
      ∑ d ∈ s, ((s.filter fun n => d ∣ n).card : ℝ) := by
    calc
      _ = ∑ n ∈ s, ∑ d ∈ s, if d ∣ n then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hdiv n hn, ← Finset.sum_filter]
        simp
      _ = _ := by rw [Finset.sum_comm]; simp
  have hl : (∑ d ∈ s, (1 : ℝ) / d) = (harmonic N : ℝ) := by
    have he : s = Ico 1 (N+1) := by
      ext d
      simp only [s, mem_Icc, mem_Ico]
      omega
    rw [he, Finset.sum_Ico_eq_sum_range]
    simp [harmonic, add_comm, one_div]
  calc
    _ = ∑ d ∈ s, ((s.filter fun n => d ∣ n).card : ℝ) := hswap
    _ ≤ ∑ d ∈ s, (N : ℝ) / d := Finset.sum_le_sum hcount
    _ = N * harmonic N := by
      rw [← hl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  dsimp only
  let N := ⌊x⌋₊ + 2
  let primes := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  let C := Real.sqrt N * Real.log x
  have hC : 0 ≤ C :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  change (∑ p ∈ primes, _) ≤ C * (N : ℝ) * (1 + Real.log N)
  have hp_range (p : ℕ) (hp : p ∈ primes) : p + 2 ∈ Icc 1 N := by
    have hh := mem_range.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by dsimp [N]; omega⟩
  calc
    _ ≤ ∑ p ∈ primes, ((p + 2).divisors.card : ℝ) * C := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      have hpN := (mem_Icc.mp (hp_range p hp)).2
      have hpx : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (by have := mem_range.mp (mem_filter.mp hp).1; omega)).trans
          (Nat.floor_le (by linarith))
      have hle : (2 : ℝ) ^ (p + 2).primeFactors.card ≤ (p + 2).divisors.card := by
        exact_mod_cast pow_card_le_divisors (by omega : p + 2 ≠ 0)
      rw [mul_assoc]
      exact mul_le_mul hle
        (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hpN))
          (Real.log_le_log (by exact_mod_cast hprime.pos) hpx)
          (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
          (Real.sqrt_nonneg _))
        (by positivity) (by positivity)
    _ = C * ∑ p ∈ primes, ((p + 2).divisors.card : ℝ) := by
      rw [Finset.mul_sum]
      simp_rw [mul_comm C]
    _ ≤ C * ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC
      let e : ℕ ↪ ℕ := ⟨(· + 2), fun _ _ h => Nat.add_right_cancel h⟩
      change (∑ p ∈ primes, ((e p).divisors.card : ℝ)) ≤ _
      rw [← Finset.sum_map (f := fun n => (n.divisors.card : ℝ)) primes e]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
        exact hp_range p hp
      · intros
        positivity
    _ ≤ _ := by
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left (sum_divisors_bound N) hC
