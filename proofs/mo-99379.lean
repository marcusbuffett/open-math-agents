import OMAStatements.S_mo_99379

open Polynomial OMA.S_mo_99379

theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  have coeff (a b c d e f l μ : ℂ) (n : ℕ) :
      PowerSeries.coeff n (gauss a b c l * gauss d e f μ) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ordinaryHypergeometricCoefficient a b c ij.1 * l ^ ij.1) *
          (ordinaryHypergeometricCoefficient d e f ij.2 * μ ^ ij.2) := by
    simp [PowerSeries.coeff_mul, gauss]
  refine ⟨coeff, ?_⟩
  intro h
  have hpos (n : ℕ) : (1 : ℂ) ≠ -(n : ℂ) := by
    intro he
    have he' := congrArg Complex.re he
    simp at he'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨p, q, u, v, κ, hκ⟩ :=
    h 1 1 1 1 1 1 1 (-1) (fun n => ⟨hpos n, hpos n⟩) one_ne_zero (by norm_num)
  have h₁ : PowerSeries.coeff 1 (generalized u v κ) = 0 := by
    rw [← hκ, coeff]
    norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, ascPochhammer_one]
  have h₂ : PowerSeries.coeff 2 (generalized u v κ) = 1 := by
    rw [← hκ, coeff]
    norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      ascPochhammer_one, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hfirst :
      ((∏ i, u i) = 0 ∨ (∏ j, v j) = 0) ∨ κ = 0 := by
    simpa [generalized, ascPochhammer_one, div_eq_zero_iff] using h₁
  have hz (w : ℂ) (hw : w = 0) : (ascPochhammer ℂ 2).eval w = 0 := by
    simp [hw]
  have hnext : PowerSeries.coeff 2 (generalized u v κ) = 0 := by
    rcases hfirst with (hu | hv) | hk
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hu
      have hp : ∏ i, (ascPochhammer ℂ 2).eval (u i) = (0 : ℂ) :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)
      simp [generalized, hp]
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hv
      have hq : ∏ j, (ascPochhammer ℂ 2).eval (v j) = (0 : ℂ) :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hz _ hj)
      simp [generalized, hq]
    · simp [generalized, hk]
  exact one_ne_zero (h₂.symm.trans hnext)
