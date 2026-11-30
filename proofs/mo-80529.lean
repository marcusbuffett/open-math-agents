import OMAStatements.S_mo_80529
import Mathlib

open Complex Filter Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  let f : ℂ → ℂ := fun z => exp z⁻¹
  let g : ℂ → ℂ := fun z => f z * exp z
  have hf (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ f z := by dsimp [f]; fun_prop
  have hg (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ g z :=
    (hf z hz).mul (by fun_prop)
  have hf₀ (z : ℂ) : f z ≠ 0 := exp_ne_zero _
  have hg₀ (z : ℂ) : g z ≠ 0 := mul_ne_zero (hf₀ _) (exp_ne_zero _)
  have hlog (z : ℂ) (hz : z ≠ 0) : logDeriv g z = logDeriv f z + 1 := by
    rw [show g = (fun z => f z * exp z) from rfl,
      logDeriv_mul z (hf₀ z) (exp_ne_zero _) (hf z hz).differentiableAt
        (by fun_prop), Complex.logDeriv_exp, Pi.one_apply]
  have essential : ¬MeromorphicAt f 0 := by
    rintro ⟨n, hn⟩
    have hpath : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hfinite := hn.continuousAt.tendsto.norm.comp hpath
    have hinf := Real.tendsto_exp_div_pow_atTop n
    apply not_tendsto_nhds_of_tendsto_atTop hinf _
    refine hfinite.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [f, smul_eq_mul, norm_pow,
      ← ofReal_inv, ← ofReal_exp, Real.norm_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg (Real.exp_pos _).le, div_eq_inv_mul, inv_pow]
  have essentialG : ¬MeromorphicAt g 0 := by
    intro h
    have h' : MeromorphicAt (fun z => g z * exp (-z)) 0 :=
      h.mul (show AnalyticAt ℂ (fun z : ℂ => exp (-z)) 0 by fun_prop).meromorphicAt
    apply essential
    have heq : (fun z => g z * exp (-z)) = f := by
      ext z
      simp [g, mul_assoc, ← exp_add]
    rwa [heq] at h'
  refine ⟨f, g, fun z hz => ⟨hf z hz, hg z hz, hf₀ z, hg₀ z⟩,
    essential, essentialG, ?_, ?_⟩
  · intro h
    have hfalse : ∀ᶠ z : ℂ in 𝓝[≠] 0, False := by
      filter_upwards [logDeriv_congr_nhdsNE h, self_mem_nhdsWithin] with z hz hnz
      rw [hlog z (by simpa using hnz)] at hz
      exact one_ne_zero (add_left_cancel (hz.symm.trans (add_zero _).symm))
    exact (show NeBot (𝓝[≠] (0 : ℂ)) from inferInstance).ne (eventually_false_iff_eq_bot.mp hfalse)
  · intro n r hr
    let u : ℂ → ℂ := fun z => z ^ n * logDeriv f z
    let v : ℂ → ℂ := fun z => z ^ n
    have hu : CircleIntegrable u 0 r := by
      apply ContinuousOn.circleIntegrable hr.le
      intro z hz
      have hz0 : z ≠ (0 : ℂ) := by
        rintro rfl
        have hz' : (0 : ℝ) = r := by simpa [Metric.mem_sphere] using hz
        exact hr.ne' hz'.symm
      have ha := hf z hz0
      exact (show ContinuousAt (fun z : ℂ => z ^ n) z by fun_prop).continuousWithinAt.mul
        ((ha.deriv.continuousAt.div ha.continuousAt (hf₀ z)).continuousWithinAt)
    have hv : CircleIntegrable v 0 r :=
      (show Continuous v by dsimp [v]; fun_prop).continuousOn.circleIntegrable hr.le
    have hvz : (∮ z in C(0, r), v z) = 0 :=
      (show Differentiable ℂ v by dsimp [v]; fun_prop).differentiableOn.diffContOnCl.circleIntegral_eq_zero hr.le
    unfold OMA.S_mo_80529.moment
    congr 1
    symm
    calc
      (∮ z in C(0, r), z ^ n * logDeriv g z) = (∮ z in C(0, r), u z + v z) := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        have hz0 : z ≠ (0 : ℂ) := by
          rintro rfl
          have hz' : (0 : ℝ) = r := by simpa [Metric.mem_sphere] using hz
          exact hr.ne' hz'.symm
        simp [u, v, hlog z hz0, mul_add]
      _ = (∮ z in C(0, r), u z) := by rw [circleIntegral.integral_add hu hv, hvz, add_zero]
