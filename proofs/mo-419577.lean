import OMAStatements.S_mo_419577
import Mathlib

open OMA.S_mo_419577 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_419577.main := by
  let f := fun x : ℝ => Real.exp x⁻¹
  let w := fun x : ℝ => ENNReal.ofReal (Real.exp (-x⁻¹))
  let ν := unitVolume.withDensity w
  have hw : Measurable w := by unfold w; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨ν, f, withDensity_absolutelyContinuous _ _, ?_, ?_, ?_⟩
  · exact withDensity_absolutelyContinuous' hw.aemeasurable
      (Filter.Eventually.of_forall fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  · rw [memLp_one_iff_integrable]
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_withDensity_eq_lintegral_mul _ hw
      hf.norm.ennreal_ofReal]
    have heq : (w * fun x => ENNReal.ofReal ‖f x‖) = fun _ => 1 := by
      funext x
      change ENNReal.ofReal (Real.exp (-x⁻¹)) * ENNReal.ofReal ‖Real.exp x⁻¹‖ = 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
    rw [heq, lintegral_const, one_mul]
    simp [unitVolume, Real.volume_Ioc]
  · intro p hp hLp
    have hpow := hLp.integrable_norm_rpow (by simp [hp]) (by simp)
    rw [ENNReal.toReal_ofReal hp.le] at hpow
    have hmono : Integrable (fun x : ℝ => x⁻¹ * p) unitVolume := by
      apply hpow.mono' (by fun_prop)
      have hz : ∀ᵐ x ∂unitVolume, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hz] with x hx
      have hx0 : 0 < x := hx.1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hp.le)]
      change x⁻¹ * p ≤ ‖Real.exp x⁻¹‖ ^ p
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
      exact (Real.add_one_le_exp _).trans' (by linarith)
    have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      change Integrable (fun x : ℝ => x⁻¹) unitVolume
      have hcancel := hmono.mul_const p⁻¹
      simpa only [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one] using hcancel
    simp at hinv
