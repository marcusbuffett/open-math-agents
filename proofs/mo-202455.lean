import OMAStatements.S_mo_202455

open OMA.S_mo_202455
open MvPolynomial Finsupp

private noncomputable def chartDegree (a : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  single 0 (a 0 + a 1) + single 1 (a 1)

private theorem chartDegree_injective : Function.Injective chartDegree := by
  intro a b hab
  have ha := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hab
  have hb := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hab
  simp [chartDegree] at ha hb
  ext i
  fin_cases i
  · change a 0 = b 0
    omega
  · exact hb

private theorem coeff_chart (a : Fin 2 →₀ ℕ) (p : Plane) :
    coeff (chartDegree a) (chart p) = coeff a p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial b c =>
    have he : chart (monomial b c) = monomial (chartDegree b) c := by
      rw [chart, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_pow, X_pow_eq_monomial, chartDegree, monomial_mul]
      simp [C_mul_monomial, single_add, add_assoc]
    rw [he, coeff_monomial, coeff_monomial]
    simp [chartDegree_injective.eq_iff]

private theorem contracted_le :
    chartIdeal.comap chart.toRingHom ≤ idealOfVars (Fin 2) ℚ ^ 2 := by
  intro p hp
  rw [mem_pow_idealOfVars_iff']
  intro a ha
  rw [← coeff_chart]
  have hI : chartIdeal =
      Ideal.span ((fun d : Fin 2 →₀ ℕ => monomial d (1 : ℚ)) ''
        {single 0 2, single 1 2}) := by
    rw [chartIdeal, Set.image_insert_eq, Set.image_singleton]
    simp [X_pow_eq_monomial]
  change chart p ∈ chartIdeal at hp
  rw [hI, mem_ideal_span_monomial_image] at hp
  by_contra hn
  obtain ⟨b, hb, hba⟩ := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  have he : degree a = a 0 + a 1 := by
    change a.sum (fun _ n => n) = a 0 + a 1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rcases hb with (rfl | hb)
  · have h0 := hba 0
    simp [chartDegree] at h0
    omega
  · have hb' : b = single 1 2 := hb
    subst b
    have h1 := hba 1
    simp [chartDegree] at h1
    omega

theorem OMA.solution : type_of% @OMA.S_mo_202455.main := by
  classical
  constructor
  · let f : Plane := chart (X 1)
    have hI0 : (X 0 : Plane) ^ 2 ∈ chartIdeal := Ideal.subset_span (by simp)
    have hI1 : (X 1 : Plane) ^ 2 ∈ chartIdeal := Ideal.subset_span (by simp)
    have hprod : f ^ 2 ∈ chartIdeal ^ 2 := by
      rw [show f = X 0 * X 1 by simp [f, chart], mul_pow, pow_two chartIdeal]
      exact Ideal.mul_mem_mul hI0 hI1
    let P : Polynomial Plane := Polynomial.X ^ 2 - Polynomial.C (f ^ 2)
    have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
    have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    refine ⟨P, hP, by simp [P, f], fun i => ?_⟩
    rw [hdeg]
    rcases i with _ | _ | i
    · have hzero : P.coeff 0 = -(f ^ 2) := by
        change (Polynomial.X ^ 2 - Polynomial.C (f ^ 2)).coeff 0 = _
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
        simp
      simpa only [hzero, Nat.sub_zero] using (chartIdeal ^ 2).neg_mem hprod
    · have hone : P.coeff 1 = 0 := by
        change (Polynomial.X ^ 2 - Polynomial.C (f ^ 2)).coeff 1 = _
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_of_ne_zero (by decide)]
        simp
      rw [hone]
      exact zero_mem _
    · have : 2 - (i + 1 + 1) = 0 := by omega
      simp [this]
  · rintro ⟨p, hp, he, hc⟩
    let n := p.natDegree
    let M := idealOfVars (Fin 2) ℚ
    let y : Plane := X 1
    have hy : y ∈ M := Ideal.subset_span ⟨1, rfl⟩
    have hterm (i : ℕ) (hi : i ∈ Finset.range n) :
        p.coeff i * y ^ i ∈ M ^ (n + 1) := by
      have hci : p.coeff i ∈ M ^ (2 * (n - i)) := by
        rw [pow_mul]
        exact (pow_le_pow_left' contracted_le (n - i)) (hc i)
      have h := Ideal.mul_mem_mul hci (Ideal.pow_mem_pow hy i)
      rw [← pow_add] at h
      have hh : n + 1 ≤ 2 * (n - i) + i := by
        have := Finset.mem_range.mp hi
        omega
      exact Ideal.pow_le_pow_right hh h
    have hsum : (∑ i ∈ Finset.range n, p.coeff i * y ^ i) ∈ M ^ (n + 1) :=
      Submodule.sum_mem _ hterm
    change p.eval y = 0 at he
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at he
    change (∑ i ∈ Finset.range n, p.coeff i * y ^ i) + y ^ n = 0 at he
    have hpow : y ^ n ∈ M ^ (n + 1) := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact (M ^ (n + 1)).neg_mem hsum
    change y ^ n ∈ idealOfVars (Fin 2) ℚ ^ (n + 1) at hpow
    rw [show y ^ n = monomial (single 1 n) 1 by simp [y, X_pow_eq_monomial],
      monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero, degree_single] at hpow
    omega
