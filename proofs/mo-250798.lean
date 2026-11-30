import OMAStatements.S_mo_250798

open OMA.S_mo_250798

theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα hx hy
  have hgap : l2Loss A J b α y - l2Loss A J b α x ≤
      α * (‖D x‖ ^ 2 - ‖D y‖ ^ 2) := by
    linarith [hy x]
  have hrough : ‖D y‖ ≤ ‖D x‖ := by
    have h := (sub_nonneg.mpr (hx y)).trans hgap
    have h' := nonneg_of_mul_nonneg_right h hα
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp h')
  refine ⟨hrough, ?_⟩
  let z := (1 / 2 : ℝ) • (x + y)
  have hAz : A z - b = (1 / 2 : ℝ) • ((A x - b) + (A y - b)) := by
    simp only [z, map_smul, map_add, smul_add, smul_sub]
    module
  have hJz : J z = (1 / 2 : ℝ) • (J x + J y) := by simp [z]
  have hA := parallelogram_law_with_norm ℝ (A x - b) (A y - b)
  have hJ := parallelogram_law_with_norm ℝ (J x) (J y)
  have hdiff : (A x - b) - (A y - b) = A (x - y) := by
    rw [map_sub]
    abel
  rw [hdiff] at hA
  rw [← map_sub] at hJ
  have hmid := hx z
  simp only [l2Loss, hAz, hJz, norm_smul, Real.norm_eq_abs] at hmid
  norm_num at hmid
  have hbound : ‖A (x - y)‖ ^ 2 + α * ‖J (x - y)‖ ^ 2 ≤
      2 * (l2Loss A J b α y - l2Loss A J b α x) := by
    simp only [l2Loss]
    nlinarith [congrArg (α * ·) hJ]
  linarith
