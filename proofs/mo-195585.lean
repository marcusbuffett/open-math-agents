import OMAStatements.S_mo_195585

open MeasureTheory Filter OMA.S_mo_195585

private theorem expSlopeContinuous : Continuous (dslope Real.exp 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr (Real.hasDerivAt_exp 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

private theorem expIntegralDerivative (x : ℝ) :
    HasDerivAt expIntegral (dslope Real.exp 0 x) x :=
  intervalIntegral.integral_hasDerivAt_right (expSlopeContinuous.intervalIntegrable _ _)
    expSlopeContinuous.aestronglyMeasurable.stronglyMeasurableAtFilter expSlopeContinuous.continuousAt

private theorem scaledExpSlope (l x : ℝ) (hx : x ≠ 0) :
    dslope Real.exp 0 (l * x) * l = (Real.exp (l * x) - 1) / x := by
  by_cases hl : l = 0
  · simp [hl]
  · rw [dslope_of_ne _ (mul_ne_zero hl hx), slope_def_field, Real.exp_zero, sub_zero]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ ha hδ hδ₁
  let l := Real.log a
  let J := combination a
  let K (x : ℝ) := dslope Real.exp 0 (l * x) * l + a * (dslope Real.exp 0 (-l * x) * -l)
  have hJ (x : ℝ) : HasDerivAt J (K x) x := by
    have hcomp (b : ℝ) : HasDerivAt (fun y => expIntegral (b * y))
        (dslope Real.exp 0 (b * x) * b) x := by
      convert! (expIntegralDerivative (b * x)).comp x ((hasDerivAt_id x).const_mul b) using 1
      simp
    exact (hcomp l).fun_add ((hcomp (-l)).const_mul a)
  have hK : Continuous K := by
    exact ((expSlopeContinuous.comp (continuous_const.mul continuous_id)).mul continuous_const).add
      (continuous_const.mul ((expSlopeContinuous.comp (continuous_const.mul continuous_id)).mul continuous_const))
  let G (x : ℝ) := J (1 - x) - J x
  have hG (x : ℝ) : HasDerivAt G (-K (1 - x) - K x) x := by
    have hline : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hcomp : HasDerivAt (fun y => J (1 - y)) (-K (1 - x)) x := by
      convert! (hJ (1 - x)).comp x hline using 1
      simp
    exact hcomp.fun_sub (hJ x)
  have hKform (u : ℝ) (hu : u ≠ 0) :
      K u = -(a ^ u - 1) * (a ^ (1 - u) - 1) / u := by
    have hExp : Real.exp l = a := Real.exp_log ha
    have hp (z : ℝ) : a ^ z = Real.exp (l * z) := Real.rpow_def_of_pos ha z
    have hcross : a * Real.exp (-l * u) = Real.exp (l * (1 - u)) := by
      rw [← hExp, ← Real.exp_add]
      congr 1
      ring
    have hprod : Real.exp (l * u) * Real.exp (l * (1 - u)) = a := by
      rw [← Real.exp_add, show l * u + l * (1 - u) = l by ring, hExp]
    simp only [K, scaledExpSlope _ _ hu, hp]
    field_simp
    simp only [neg_mul] at hcross ⊢
    linear_combination hprod + hcross
  have hh (x : ℝ) (hx : x ≠ 0) (hx₁ : x ≠ 1) :
      (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x)) = -K (1 - x) - K x := by
    have hs : 1 - x ≠ 0 := sub_ne_zero.mpr hx₁.symm
    rw [hKform _ hx, hKform _ hs, sub_sub_cancel]
    field_simp
    ring
  calc
    (∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x))) =
        ∫ x in δ..1, -K (1 - x) - K x := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1]
            with x hx hx₁ _
          exact hh x hx hx₁
    _ = G 1 - G δ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hG x)
      (((hK.comp (continuous_const.sub continuous_id)).neg.sub hK).intervalIntegrable _ _)
    _ = J δ - J (1 - δ) - J 1 := by
      have hz : J 0 = 0 := by simp [J, combination, expIntegral]
      simp only [G, sub_self, hz, zero_sub]
      ring
