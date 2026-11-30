import OMAStatements.S_mo_23404

open MeasureTheory Set OMA.S_mo_23404

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  let D := fun w => differences known target (U w)
  have hmap (i : Fin m) (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ w, g (U w i) ∂μ) = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, g x := by
    rw [← integral_map (hU i).measurable.aemeasurable hg.aestronglyMeasurable,
      (hU i).map_eq, uniform, intervalIntegral.integral_of_le (by norm_num),
      integral_smul_measure]
    simp
  have hsupport (i : Fin m) : ∀ᵐ w ∂μ, U w i ∈ Ioc (-1 : ℝ) 1 := by
    apply (ae_map_iff (hU i).measurable.aemeasurable measurableSet_Ioc).mp
    rw [(hU i).map_eq]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have hcoord (i : Fin m) : Integrable (fun w => (target i - U w i) ^ 2) μ := by
    have hmeas := (hU i).measurable
    apply (integrable_const ((|target i| + 1) ^ 2)).mono' (by fun_prop)
    filter_upwards [hsupport i] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |U w i| ≤ 1 := abs_le.mpr ⟨hw.1.le, hw.2⟩
    have ht := (abs_sub (target i) (U w i)).trans (add_le_add_right habs _)
    nlinarith [sq_abs (target i - U w i), abs_nonneg (target i - U w i), abs_nonneg (target i)]
  have hd2 (w : Ω) : ‖D w‖ ^ 2 = (∑ i, known i ^ 2) + ∑ i, (target i - U w i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rfl
  have hsquare : Integrable (fun w => ‖D w‖ ^ 2) μ := by
    have hi := (integrable_const (μ := μ) (∑ i, known i ^ 2)).add
      (integrable_finsetSum Finset.univ fun i _ => hcoord i)
    exact hi.congr (Filter.Eventually.of_forall fun w => (hd2 w).symm)
  have hm : Measurable D := by
    refine (WithLp.measurable_toLp _ _).comp (measurable_pi_lambda _ fun i => ?_)
    cases i with
    | inl i => exact measurable_const
    | inr i => exact measurable_const.sub (hU i).measurable
  have hd : Integrable D μ := by
    apply ((integrable_const (1 : ℝ)).add hsquare).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun w => by dsimp; nlinarith [sq_nonneg (‖D w‖ - 1)])
  have hmean : (∫ w, D w ∂μ) = differences known target 0 := by
    ext i
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ⊕ Fin m => ℝ) i
    change L (∫ w, D w ∂μ) = _
    rw [← L.integral_comp_comm hd]
    cases i with
    | inl i => simp [L, D, differences]
    | inr i =>
      change (∫ w, target i - U w i ∂μ) = target i - 0
      rw [hmap i (fun x => target i - x) (by fun_prop),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)]
      simp [integral_id]
      ring
  refine ⟨hmean ▸ norm_integral_le_integral_norm D, ?_⟩
  have hs (i : Fin m) : (∫ w, (target i - U w i) ^ 2 ∂μ) = target i ^ 2 + 1 / 3 := by
    rw [hmap i (fun x => (target i - x)^2) (by fun_prop)]
    have he (x : ℝ) : (target i - x)^2 = target i ^ 2 - (2 * target i) * x + x ^ 2 := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    simp
    ring
  have hsum : (∫ w, ‖D w‖ ^ 2 ∂μ) = ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [hd2]
    rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun i _ => hcoord i),
      integral_finsetSum _ (fun i _ => hcoord i), EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_sum_type]
    simp [hs, differences, Finset.sum_add_distrib]
    ring
  have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun w => show ‖D w‖ ^ 2 ∈ Ici (0 : ℝ) from mem_Ici.mpr (sq_nonneg _)))
    hsquare (by simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hd.norm)
  rw [hsum] at hj
  simpa [Real.sqrt_sq_eq_abs] using hj
