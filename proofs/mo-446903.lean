import OMAStatements.S_mo_446903

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_446903.main := by
  intro E _ _ _ _ ell u hu
  let B : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let μ : Measure E := (gaussianReal 0 1).map B
  have : IsGaussian μ := by unfold μ; infer_instance
  have hMap : μ.map ell = gaussianReal 0 1 := by
    rw [show μ = (gaussianReal 0 1).map B from rfl,
      Measure.map_map ell.continuous.measurable B.continuous.measurable]
    have h : (ell : E → ℝ) ∘ B = id := by
      funext t
      simp [B, hu]
    rw [h, Measure.map_id]
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · intro L
    rw [show μ = (gaussianReal 0 1).map B from rfl,
      integral_map B.continuous.measurable.aemeasurable L.continuous.aestronglyMeasurable]
    simp [B, integral_mul_const, integral_id_gaussianReal]
  · intro C hC
    let d := C * ‖ell‖
    let a := 2 * (d + 1)
    have hd : 0 ≤ d := mul_nonneg hC (norm_nonneg _)
    have ha : 0 < a := by dsimp [a]; linarith
    let expF (b : ℝ) (x : E) := Real.exp (b * ell x)
    have hExp (b : ℝ) : (∫ x, expF b x ∂μ) = Real.exp (b ^ 2 / 2) := by
      simpa [mgf, expF] using mgf_gaussianReal hMap b
    have hExpInt (b : ℝ) : Integrable (expF b) μ := by
      apply (mgf_pos_iff.mp ?_)
      rw [mgf_gaussianReal hMap]
      exact Real.exp_pos _
    let m := Real.exp (a ^ 2 / 2)
    let F (x : E) := expF a x - m
    have hm : 0 < m := Real.exp_pos _
    have hF : ContDiff ℝ ⊤ F := by unfold F expF; fun_prop
    have hFi : Integrable F μ := (hExpInt a).sub (integrable_const m)
    have hMean : (∫ x, F x ∂μ) = 0 := by
      rw [show F = fun x => expF a x - m from rfl, integral_sub (hExpInt a) (integrable_const m),
        hExp, integral_const]
      simp [m]
    have hSq (x : E) : F x ^ 2 = expF (2 * a) x - (2 * m) * expF a x + m ^ 2 := by
      have ht : expF (2 * a) x = (expF a x) ^ 2 := by
        unfold expF
        rw [show 2 * a * ell x = a * ell x + a * ell x by ring, Real.exp_add, pow_two]
      rw [ht]
      unfold F
      ring
    have hSqInt : Integrable (fun x => F x ^ 2) μ := by
      simp_rw [hSq]
      exact ((hExpInt _).sub ((hExpInt _).const_mul _)).add (integrable_const _)
    have hVar : (∫ x, F x ^ 2 ∂μ) = m ^ 2 * (Real.exp (a ^ 2) - 1) := by
      simp_rw [hSq]
      let g : E → ℝ := fun x => expF (2 * a) x - (2 * m) * expF a x
      have hg : Integrable g μ := (hExpInt _).sub ((hExpInt _).const_mul _)
      change (∫ x, g x + (fun _ : E => m ^ 2) x ∂μ) = _
      rw [integral_add hg (integrable_const (m ^ 2))]
      have hgInt : (∫ x, g x ∂μ) =
          (∫ x, expF (2 * a) x ∂μ) - ∫ x, (2 * m) * expF a x ∂μ :=
        integral_sub (hExpInt _) ((hExpInt _).const_mul _)
      rw [hgInt, integral_const_mul, hExp, hExp]
      have hExpTwo : Real.exp ((2 * a) ^ 2 / 2) = m ^ 2 * Real.exp (a ^ 2) := by
        unfold m
        rw [show (2 * a) ^ 2 / 2 = (a ^ 2 / 2 + a ^ 2 / 2) + a ^ 2 by ring,
          Real.exp_add, Real.exp_add, pow_two]
        ring
      rw [hExpTwo, integral_const]
      simp only [probReal_univ, one_smul]
      change m ^ 2 * Real.exp (a ^ 2) - 2 * m * m + m ^ 2 = _
      ring
    have hNorm (x : E) : ‖fderiv ℝ F x‖ = (a * ‖ell‖) * expF a x := by
      have hlin : HasFDerivAt (fun y => a * ell y) (a • ell) x := ell.hasFDerivAt.const_smul a
      have h := ((Real.hasDerivAt_exp (a * ell x)).comp_hasFDerivAt x hlin).sub_const m
      have heq : fderiv ℝ F x = Real.exp (a * ell x) • (a • ell) := h.fderiv
      rw [heq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_of_pos ha]
      unfold expF
      ring
    have hNormInt : Integrable (fun x => ‖fderiv ℝ F x‖) μ := by
      simp_rw [hNorm]
      exact (hExpInt _).const_mul _
    refine ⟨F, hF, hFi, hSqInt, hNormInt, hMean, ?_⟩
    simp_rw [hNorm]
    rw [integral_const_mul, hExp, hVar]
    have hA : d ^ 2 < a ^ 2 / 2 := by
      unfold a
      nlinarith [sq_nonneg d]
    have hMul := mul_lt_mul_of_pos_left hA (sq_pos_of_pos ha)
    have hq := Real.quadratic_le_exp_of_nonneg (sq_nonneg a)
    have hGap : a ^ 2 * d ^ 2 < Real.exp (a ^ 2) - 1 := by
      nlinarith [hMul, hq, sq_nonneg a]
    calc
      (C * (a * ‖ell‖ * Real.exp (a ^ 2 / 2))) ^ 2 =
          m ^ 2 * (a ^ 2 * d ^ 2) := by unfold d m; ring
      _ < m ^ 2 * (Real.exp (a ^ 2) - 1) := mul_lt_mul_of_pos_left hGap (sq_pos_of_pos hm)
