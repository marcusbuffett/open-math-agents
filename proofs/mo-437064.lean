import OMAStatements.S_mo_437064
import Mathlib

open Set MeasureTheory ProbabilityTheory
open OMA.S_mo_437064 (cdf convolution)
open scoped ENNReal NNReal

private theorem pdf_product (v : ℝ≥0) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * Real.pi * (2 * (v : ℝ))) * Real.sqrt (2 * Real.pi * ((v : ℝ) / 2)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hexp : -(x ^ 2) / (2 * (v : ℝ)) + -((x + d) ^ 2) / (2 * (v : ℝ)) =
      -(d ^ 2) / (2 * (2 * (v : ℝ))) + -((x - -d / 2) ^ 2) / (2 * ((v : ℝ) / 2)) := by
    field_simp
    ring
  calc
    _ = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
        (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) *
          Real.exp (-((x + d) ^ 2) / (2 * (v : ℝ)))) := by ac_rfl
    _ = _ := by
      rw [← mul_inv, ← Real.exp_add, hsqrt, hexp, Real.exp_add, mul_inv]
      ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d
  let ν := gaussianReal (-d / 2) (v / 2)
  let C : ℝ≥0∞ := (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d
  let f : ℝ → ℝ≥0∞ := fun x => cdf v (x + d) ^ r
  have hv₂ : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp [gaussianPDF])
  have hf : Measurable f := by
    have hmono : Monotone (cdf v) := fun x y h => measure_mono (Iic_subset_Iic.mpr h)
    exact (hmono.measurable.comp (measurable_id.add_const d)).pow_const r
  have heq : convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    change convolution v r d = C * (∫⁻ x, f x ∂ν)
    unfold OMA.S_mo_437064.convolution
    rw [← lintegral_const_mul' C f hC]
    unfold ν
    rw [gaussianReal_of_var_ne_zero _ hv₂, lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussianPDF _ _) (show Measurable (fun x : ℝ => C * f x) from measurable_const.mul hf)]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply, C, f]
    rw [show gaussianPDF 0 v x * ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) *
          cdf v (x + d) ^ r) =
        (r + 1 : ℕ) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) *
          cdf v (x + d) ^ r by ac_rfl,
      pdf_product v hv]
    ac_rfl
  refine ⟨heq, fun S hS => ⟨?_, ?_⟩⟩
  · rw [heq]
    gcongr
    exact Measure.restrict_le_self
  · rw [heq, ← lintegral_add_compl f hS, mul_add]
    gcongr
    calc
      ∫⁻ x in Sᶜ, f x ∂ν ≤ ∫⁻ _ in Sᶜ, (1 : ℝ≥0∞) ∂ν := by
        apply lintegral_mono
        intro x
        have h : cdf v (x + d) ≤ 1 := by
          simpa [OMA.S_mo_437064.cdf] using
            (measure_mono (subset_univ (Iic (x + d))) :
              gaussianReal 0 v (Iic (x + d)) ≤ gaussianReal 0 v univ)
        exact pow_le_one₀ bot_le h
      _ = ν Sᶜ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
