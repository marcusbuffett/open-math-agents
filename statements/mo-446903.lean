import Mathlib

/-! Source: https://mathoverflow.net/questions/446903 -/

namespace OMA.S_mo_446903

open MeasureTheory ProbabilityTheory

/-- The Gaussian (2,1) Poincare inequality fails for a fixed centered Gaussian supported on a line, even for smooth, mean-zero functions. -/
theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ell : E →L[ℝ] ℝ) (u : E), ell u = 1 →
    ∃ μ : Measure E, IsGaussian μ ∧
      (∀ L : E →L[ℝ] ℝ, ∫ x, L x ∂μ = 0) ∧
      ∀ C : ℝ, 0 ≤ C →
        ∃ F : E → ℝ, ContDiff ℝ ⊤ F ∧ Integrable F μ ∧
          Integrable (fun x => F x ^ 2) μ ∧
          Integrable (fun x => ‖fderiv ℝ F x‖) μ ∧
          (∫ x, F x ∂μ) = 0 ∧
          (C * ∫ x, ‖fderiv ℝ F x‖ ∂μ) ^ 2 < ∫ x, F x ^ 2 ∂μ := by sorry

end OMA.S_mo_446903
