import OMAStatements.S_mo_421011
import Mathlib

open MeasureTheory OMA.S_mo_421011
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_421011.main := by
  intro n hn
  let ψ : E n → ℝ := fun k ↦ Real.exp (-Real.pi * ‖k‖ ^ 2)
  let f : E n → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / (4 * Real.pi))
  have hp : 0 < (Real.pi : ℂ).re := Real.pi_pos
  have hp' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hψ (k : E n) : (ψ k : ℂ) = Complex.exp (-(Real.pi : ℂ) * ‖k‖ ^ 2) := by
    simp [ψ, Complex.ofReal_exp]
  have hfi (x : E n) : (f x : ℂ) =
      Complex.exp (Complex.I ^ 2 * ‖x‖ ^ 2 / (4 * (Real.pi : ℂ))) := by
    simp [f, Complex.I_sq, Complex.ofReal_exp]
  refine ⟨ψ, f, ?_, fun _ ↦ Real.exp_pos _, ?_, ?_⟩
  · have hi : Integrable (fun k : E n ↦ (ψ k : ℂ)) := by
      simpa only [hψ, zero_mul, add_zero] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E n) hp 0 0
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hi
  · intro x
    simp_rw [hψ, ← Complex.exp_add]
    simp_rw [show ∀ k : E n, ⟪k, x⟫ = ⟪x, k⟫ from fun k ↦ real_inner_comm x k]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hp, div_self hp', Complex.one_cpow, one_mul, hfi]
  · intro x
    let _ : NeZero n := ⟨hn⟩
    have hlt (y : E n) (hy : ‖x‖ < ‖y‖) : f y < f x := by
      apply Real.exp_lt_exp.mpr
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith [norm_nonneg x, norm_nonneg y]
    by_cases hx : x = 0
    · obtain ⟨y, hy⟩ := exists_ne (0 : E n)
      exact ⟨y, hlt y (by simpa [hx] using norm_pos_iff.mpr hy)⟩
    · refine ⟨(2 : ℝ) • x, hlt _ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [norm_pos_iff.mpr hx]
