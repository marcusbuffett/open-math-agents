import OMAStatements.S_mo_294677

open OMA.S_mo_294677
open scoped BigOperators

open Matrix Matrix.SpecialLinearGroup

private def shear (t : ℝ) : SL3 :=
  transvection (i := (0 : Fin 3)) (j := 1) (by decide) t

private theorem shear_continuous : Continuous shear := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun t : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.single 0 1 t)
  apply continuous_matrix
  intro i j
  by_cases hi : (0 : Fin 3) = i <;> by_cases hj : (1 : Fin 3) = j <;>
    simp [Matrix.single, hi, hj] <;> fun_prop

private theorem shear_ne : shear 1 ≠ 1 := by
  intro h
  have he := congrArg (fun g : SL3 => (g.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  norm_num [shear, transvection_coe, Matrix.single_apply] at he

private theorem right_product (t : ℝ) (ht : t ≠ 0) :
    shear t * diag2n (i := (0 : Fin 3)) (j := 2) (by decide) t ht =
      diag2n (i := (0 : Fin 3)) (j := 2) (by decide) t ht * shear 1 := by
  apply Subtype.ext
  ext i j
  simp only [coe_mul, diag2n_coe, mul_diagonal, diagonal_mul, shear, transvection_coe]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply, Matrix.one_apply, h12]

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hc hn hsep hl
  refine ⟨d (shear 1) 1, lt_of_le_of_ne (hn _ _) (Ne.symm fun h => shear_ne ((hsep _ _).mp h)), ?_⟩
  intro ε hε
  have hcont : Continuous (fun t => d (shear t) 1) := hc.comp shear_continuous
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) ε hε
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; linarith
  let y : SL3 := diag2n (i := (0 : Fin 3)) (j := 2) (by decide) t ht.ne'
  have hnear := hball (show dist t 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith)
  have h0 : shear 0 = 1 := transvection_coeff_zero _
  simp only [h0, (hsep 1 1).mpr rfl, Real.dist_eq, sub_zero] at hnear
  refine ⟨shear t, y, (le_abs_self _).trans_lt hnear, ?_⟩
  rw [show shear t * y = y * shear 1 from right_product t ht.ne']
  simpa using hl (shear 1) 1 y
