import OMAStatements.S_mo_332325

open OMA.S_mo_332325 MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d μ S hS
  let ρ := multivariateGaussian μ S
  let Z := coordinateMax (d := d)
  have hZ : Continuous Z := Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun i _ => (EuclideanSpace.proj i).continuous)
  have hdeviation (x : EuclideanSpace ℝ (Fin (d + 1))) : |Z x - Z μ| ≤ ‖x - μ‖ := by
    have hb (i : Fin (d + 1)) : |x i - μ i| ≤ ‖x - μ‖ :=
      PiLp.norm_apply_le (x - μ) i
    rw [abs_le]
    constructor
    · have h : Z μ ≤ Z x + ‖x - μ‖ := Finset.sup'_le _ _ fun i hi => by
        have h₁ := (abs_le.mp (hb i)).1
        have h₂ : x i ≤ Z x := Finset.le_sup' (fun j => x j) hi
        linarith
      linarith
    · have h : Z x ≤ Z μ + ‖x - μ‖ := Finset.sup'_le _ _ fun i hi => by
        have h₁ := (abs_le.mp (hb i)).2
        have h₂ : μ i ≤ Z μ := Finset.le_sup' (fun j => μ j) hi
        linarith
      linarith
  have hLp : MemLp (fun x => x - μ) 2 ρ := IsGaussian.memLp_two_id.sub (memLp_const μ)
  have hZLp : MemLp (fun x => Z x - Z μ) 2 ρ :=
    hLp.mono (by fun_prop) (Filter.Eventually.of_forall hdeviation)
  have hCoord (i : Fin (d + 1)) : MemLp (fun x => x i - μ i) 2 ρ :=
    hLp.mono (by fun_prop) (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (x - μ) i)
  have hm (i : Fin (d + 1)) : ∫ x, x i ∂ρ = μ i := by
    change ∫ x, (EuclideanSpace.proj i) x ∂ρ = _
    rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
    simp [ρ]
  change variance Z ρ ≤ _
  rw [← variance_sub_const hZ.measurable.aestronglyMeasurable (Z μ), variance_eq_sub hZLp]
  apply (sub_le_self _ (sq_nonneg _)).trans
  calc
    (∫ x, (Z x - Z μ)^2 ∂ρ) ≤ ∫ x, ‖x - μ‖^2 ∂ρ := by
      apply integral_mono hZLp.integrable_sq hLp.norm.integrable_sq
      intro x
      nlinarith [sq_abs (Z x - Z μ), hdeviation x, norm_nonneg (x - μ), abs_nonneg (Z x - Z μ)]
    _ = Matrix.trace S := by
      simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [← hm i, ← variance_eq_integral (by fun_prop)]
        exact variance_eval_multivariateGaussian hS i
      · intro i _
        exact (hCoord i).integrable_sq
