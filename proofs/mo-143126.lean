import OMAStatements.S_mo_143126
import Mathlib

open Filter Set MeasureTheory OMA.S_mo_143126
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L _
  have hp (x : ℝ) : 0 < 1 + x ^ 2 * σ ^ 2 := by positivity
  have hbase : Continuous (fun x : ℝ ↦ 1 + x ^ 2 * σ ^ 2) := by fun_prop
  have hpow : Continuous (fun x : ℝ ↦ Real.rpow (1 + x ^ 2 * σ ^ 2) L) :=
    hbase.rpow_const fun x ↦ Or.inl (hp x).ne'
  have hnum : Continuous (numerator α β σ L) := by
    unfold numerator
    refine (Complex.continuous_exp.comp (Continuous.div (by fun_prop)
      (Complex.continuous_ofReal.comp hbase) (fun x ↦ by simpa only [Function.comp_apply, Complex.ofReal_ne_zero] using (hp x).ne'))).div
        (Complex.continuous_ofReal.comp hpow) fun x ↦ by
      apply Complex.ofReal_ne_zero.mpr
      exact (Real.rpow_pos_of_pos (hp x) L).ne'
  let h : ℝ → ℝ := fun x ↦ (numerator α β σ L x).re
  have hc : Continuous h := Complex.continuous_re.comp hnum
  have hzero : h 0 = Real.exp α := by simp [h, numerator, ← Complex.ofReal_exp]
  let c := Real.exp α / 2
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hev : ∀ᶠ x : ℝ in 𝓝 0, c < h x := by
    apply hc.continuousAt.tendsto.eventually
    apply Ioi_mem_nhds
    rw [hzero]
    dsimp [c]
    linarith [Real.exp_pos α]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  have hlog : Tendsto (fun ε : ℝ ↦ c * (Real.log δ - Real.log ε)) (𝓝[>] 0) atTop := by
    have h := Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg (show -c < 0 by linarith)
    convert tendsto_atTop_add_const_left _ (c * Real.log δ) h using 1
    funext ε
    ring
  apply tendsto_atTop_mono' _ _ hlog
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ
  filter_upwards [hnear] with ε hε
  have heq : c * (Real.log δ - Real.log ε) = ∫ x in ε..δ, c * x⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 hδ,
      Real.log_div hδ.ne' hε.1.ne']
  rw [heq]
  have hint (f : ℝ → ℝ) (hcont : ContinuousOn f (Ioi 0)) :
      IntervalIntegrable f volume ε δ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hε.2.le]
    exact hcont.mono fun t ht ↦ hε.1.trans_le ht.1
  have hreal (x : ℝ) : (integrand α β σ L x).re = h x / x := by
    exact Complex.div_ofReal_re _ _
  simp_rw [hreal]
  apply intervalIntegral.integral_mono_on hε.2.le
    (hint _ (continuousOn_const.mul (continuousOn_inv₀.mono fun _ hx ↦ hx.ne')))
    (hint _ (hc.continuousOn.div continuous_id.continuousOn fun _ hx ↦ hx.ne'))
  intro x hx
  have hx0 := hε.1.trans_le hx.1
  have hxr : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact hx.2.trans_lt (by dsimp [δ]; linarith)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hball x hxr).le (inv_nonneg.mpr hx0.le)
