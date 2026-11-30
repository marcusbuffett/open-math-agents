import OMAStatements.S_mo_363511

open OMA.S_mo_363511
open scoped BigOperators

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

private theorem kernel_bounds {t : ℝ} (ht : 0 < t) (s : ℝ≥0) :
    0 ≤ differenceKernel t s ∧ differenceKernel t s ≤ (s : ℝ) := by
  have hs : 0 ≤ (s : ℝ) := s.property
  have he : Real.exp (-t * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hs)
  constructor
  · exact div_nonneg (sub_nonneg.mpr he) ht.le
  · apply (div_le_iff₀ ht).mpr
    have h := Real.add_one_le_exp (-t * (s : ℝ))
    linarith

private theorem kernel_limit (s : ℝ≥0) :
    Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
  have hmul : HasDerivAt (fun t : ℝ => -t * (s : ℝ)) (-(s : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (s : ℝ))
  have hex : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s : ℝ))) (s : ℝ) 0 := by
    simpa only [neg_mul, zero_mul, neg_zero, Real.exp_zero, one_mul, zero_sub, neg_neg]
      using hmul.exp.const_sub (1 : ℝ)
  simpa [differenceKernel, div_eq_mul_inv, mul_comm] using hex.tendsto_slope_zero_right

private theorem kernel_integrable (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (differenceKernel t) μ := by
  apply (integrable_const (t⁻¹ : ℝ)).mono' (by unfold differenceKernel; fun_prop)
  filter_upwards [] with s
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds ht s).1]
  unfold differenceKernel
  rw [← one_div]
  exact (div_le_div_iff_of_pos_right ht).2 (by linarith [Real.exp_pos (-t * (s : ℝ))])

theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB h
  have hB' : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    apply ((integrable_const (1 : ℝ)).add hB).mono' (by fun_prop)
    filter_upwards [] with s
    change ‖(s : ℝ)‖ ≤ 1 + (s : ℝ)^2
    rw [Real.norm_of_nonneg (show 0 ≤ (s : ℝ) from s.property)]
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hupper (t : ℝ) (ht : 0 < t) :
      (∫ s, differenceKernel t s ∂μA) ≤ ∫ s, (s : ℝ) ∂μB :=
    (h t ht).trans (integral_mono (kernel_integrable μB ht) hB' (fun s => (kernel_bounds ht s).2))
  have hbound : (∫⁻ s, ENNReal.ofReal (s : ℝ) ∂μA) ≤
      ENNReal.ofReal (∫ s, (s : ℝ) ∂μB) := by
    let l : Filter ℝ := 𝓝[>] (0 : ℝ)
    let F : ℝ → ℝ≥0 → ℝ≥0∞ := fun t s => ENNReal.ofReal (differenceKernel t s)
    have hf (s : ℝ≥0) : Tendsto (fun t => F t s) l (𝓝 (ENNReal.ofReal (s : ℝ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (kernel_limit s)
    have hmeas (t : ℝ) : Measurable (F t) := by
      unfold F differenceKernel
      fun_prop
    calc
      _ = ∫⁻ s, liminf (fun t => F t s) l ∂μA := by simp_rw [(hf _).liminf_eq]
      _ ≤ liminf (fun t => ∫⁻ s, F t s ∂μA) l := lintegral_liminf_le hmeas
      _ ≤ _ := by
        apply Filter.liminf_le_of_frequently_le
        · apply Filter.Eventually.frequently
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := ht
          rw [show (∫⁻ s, F t s ∂μA) = ENNReal.ofReal (∫ s, differenceKernel t s ∂μA) from
            (ofReal_integral_eq_lintegral_ofReal (kernel_integrable μA ht')
              (Eventually.of_forall (fun s => (kernel_bounds ht' s).1))).symm]
          exact ENNReal.ofReal_le_ofReal (hupper t ht')
        · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
  have hA : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg NNReal.zero_le_coe] using hbound.trans_lt ENNReal.ofReal_lt_top
  have hlim : Tendsto (fun t => ∫ s, differenceKernel t s ∂μA) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s, (s : ℝ) ∂μA)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ))
    · exact Eventually.of_forall (fun t => by unfold differenceKernel; fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall (fun s => by
        rw [Real.norm_of_nonneg (kernel_bounds ht s).1]
        exact (kernel_bounds ht s).2)
    · exact hA
    · exact Eventually.of_forall kernel_limit
  refine ⟨hA, hlim, ?_⟩
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hupper t ht
