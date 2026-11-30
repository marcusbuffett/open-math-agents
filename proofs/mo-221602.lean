import OMAStatements.S_mo_221602

open MeasureTheory Set OMA.S_mo_221602
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hc hf hfourier T hT
  let W := T / (2 * Real.pi)
  have hW : 0 ≤ W := by positivity
  have hband : MeasurableSet (band T) := measurableSet_Ioc
  let g (x w : ℝ) := Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * f x
  have hprod : Integrable (Function.uncurry g) (volume.prod (volume.restrict (band T))) := by
    let _ : IsFiniteMeasure (volume.restrict (band T)) := by unfold band; infer_instance
    have hf' := hf.comp_fst (volume.restrict (band T))
    apply hf'.norm.mono' _ ?_
    · exact (by fun_prop : Continuous (Function.uncurry g)).aestronglyMeasurable
    · filter_upwards with z
      simp [Function.uncurry, g, Complex.norm_exp]
  have hker (x : ℝ) (hx : x ≠ 0) :
      (∫ w in band T, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I)) =
        (1 / (Real.pi : ℂ)) * ((Real.sin (T * x) / x : ℝ) : ℂ) := by
    let c : ℂ := (↑(-2 * Real.pi * x) : ℂ) * Complex.I
    have hc0 : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx)) Complex.I_ne_zero
    have hmul (w : ℝ) : (↑(-2 * Real.pi * x * w) : ℂ) * Complex.I = c * w := by
      push_cast
      dsimp [c]
      push_cast
      ring
    simp_rw [hmul]
    rw [show band T = Ioc (-W) W from rfl, ← intervalIntegral.integral_of_le (by linarith),
      integral_exp_mul_complex hc0]
    have hp : -2 * Real.pi * x * W = -(T * x) := by
      dsimp [W]
      field_simp [Real.pi_ne_zero]
    have hm : -2 * Real.pi * x * (-W) = T * x := by linarith
    rw [← hmul, ← hmul, hp, hm]
    simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    dsimp [c]
    push_cast
    field_simp [Real.pi_ne_zero, hx, Complex.I_ne_zero]
    ring
  have htr : (∫ w in band T, 𝓕 f w) =
      (1 / (Real.pi : ℂ)) * (∫ x : ℝ, f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    change (∫ w in band T, ∫ x : ℝ, g x w) = _
    rw [← integral_integral_swap hprod, ← integral_const_mul]
    apply integral_congr_ae
    have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hzero] with x hx
    simp only [g, integral_mul_const, hker x hx]
    ring
  have hinv := congrFun (hc.fourierInv_fourier_eq hf hfourier) 0
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp at hinv
  rw [← htr, ← hinv, ← integral_add_compl hband hfourier]
  simpa using norm_integral_le_integral_norm (μ := volume.restrict (band T)ᶜ) (𝓕 f)
