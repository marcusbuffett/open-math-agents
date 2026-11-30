import OMAStatements.S_mo_371226
import Mathlib

open Set MeasureTheory OMA.S_mo_371226

private theorem gamma_formula (α a : ℝ) (hα : -1 < α) (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(a * t))) =
      (1 / a) ^ (α + 1) * Real.Gamma (α + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1)
    (by linarith) ha
  rwa [add_sub_cancel_right] at h

theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  constructor
  · intro f hf C α b hC hα hbound z hz
    let a := z.re - b
    have ha : 0 < a := sub_pos.mpr hz
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let w (t : ℝ) : ℝ := t ^ α * Real.exp (-(a * t))
    have hw : Integrable w μ := by
      simpa [w, μ, IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow hα (show 0 < (1 : ℝ) by norm_num) ha
    let g (t : ℝ) := Complex.exp (-z * (t : ℂ)) * f t
    have hg : Measurable g := (by fun_prop : Measurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))).mul hf
    have hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ C * w t := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have h := mul_le_mul_of_nonneg_left (hbound t ht0) (Real.exp_nonneg (-(z.re * t)))
      have he : Real.exp (-(z.re * t)) * (C * (t ^ α * Real.exp (b * t))) = C * w t := by
        dsimp [w, a]
        rw [show Real.exp (-(z.re * t)) * (C * (t ^ α * Real.exp (b * t))) =
          C * (t ^ α * (Real.exp (-(z.re * t)) * Real.exp (b * t))) by ring, ← Real.exp_add]
        congr 3
        ring
      simpa [g, norm_mul, Complex.norm_exp, Complex.mul_re, he] using h
    have hgi : Integrable g μ := (hw.const_mul C).mono' hg.aestronglyMeasurable hb
    calc
      ‖laplace f z‖ ≤ ∫ t, ‖g t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, C * w t ∂μ := integral_mono_ae hgi.norm (hw.const_mul C) hb
      _ = _ := by rw [integral_const_mul, gamma_formula α a hα ha]
  · intro α b σ hα hσ
    unfold laplace
    have he (t : ℝ) : Complex.exp (-(σ : ℂ) * (t : ℂ)) *
        ((t ^ α * Real.exp (b * t) : ℝ) : ℂ) =
        ((t ^ α * Real.exp (-((σ - b) * t)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      congr 1
      rw [show Real.exp (-σ * t) * (t ^ α * Real.exp (b * t)) =
        t ^ α * (Real.exp (-σ * t) * Real.exp (b * t)) by ring, ← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    have heq := integral_complex_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t ↦ t ^ α * Real.exp (-((σ - b) * t)))
    exact heq.trans (congrArg Complex.ofReal (gamma_formula α (σ - b) hα (sub_pos.mpr hσ)))
