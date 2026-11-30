import OMAStatements.S_mo_428658

open MeasureTheory OMA.S_mo_428658

theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  classical
  intro n M μ _ _
  let f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun R => Real.exp (Matrix.trace (R.val * M))
  have hcont : Continuous f := by
    unfold f
    apply Real.continuous_exp.comp
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hval : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.val) :=
      continuous_induced_dom
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (hval.matrix_elem i j).mul continuous_const
  have htrace (R : Matrix.orthogonalGroup (Fin n) ℝ) :
      |Matrix.trace (R.val * M)| ≤ entrySum M := by
    have hR := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.property
    have entry (i j : Fin n) : |R.val i j| ≤ 1 := by
      have row : (∑ k, R.val i k ^ 2) = 1 := by
        simpa [Matrix.mul_apply, pow_two] using congrArg (fun m : Matrix (Fin n) (Fin n) ℝ => m i i) hR
      have hle := Finset.single_le_sum (f := fun k => R.val i k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      rw [row] at hle
      rw [abs_le]
      constructor <;> nlinarith
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entrySum]
    calc
      |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, |∑ j, R.val i j * M j i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i, ∑ j, |M j i| := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (entry i j)
      _ = ∑ i, ∑ j, |M i j| := Finset.sum_comm
  have upper (R : Matrix.orthogonalGroup (Fin n) ℝ) : f R ≤ Real.exp (entrySum M) :=
    Real.exp_le_exp.mpr ((abs_le.mp (htrace R)).2)
  have lower (R : Matrix.orthogonalGroup (Fin n) ℝ) : Real.exp (-entrySum M) ≤ f R :=
    Real.exp_le_exp.mpr ((abs_le.mp (htrace R)).1)
  have hi : Integrable f μ := (integrable_const (Real.exp (entrySum M))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun R => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact upper R)
  change Real.exp (-entrySum M) ≤ (∫ R, f R ∂μ) ∧ (∫ R, f R ∂μ) ≤ Real.exp (entrySum M)
  constructor
  · simpa using integral_mono (integrable_const (Real.exp (-entrySum M))) hi lower
  · simpa using integral_mono hi (integrable_const (Real.exp (entrySum M))) upper
