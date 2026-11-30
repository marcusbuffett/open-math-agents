import Mathlib

/-! Source: https://mathoverflow.net/questions/87098 -/

namespace OMA.S_mo_87098

open MeasureTheory Set Filter
open scoped Topology ENNReal
scoped instance : MeasurableSpace C(ℝ, ℝ) := borel _

scoped instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- The stationary one-time law from the iterated Brownian motion calculation. -/
noncomputable def limitLaw : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-2 * |x|)))

/-- Laws on continuous paths with the specified marginals for every positive time. -/
def HasLimitMarginals (μ : Measure C(ℝ, ℝ)) : Prop :=
  ∀ t : ℝ, 0 < t → Measure.map (fun p : C(ℝ, ℝ) => p t) μ = limitLaw

/-- The limiting time-independent Laplace marginal has continuous path realizations, but cannot be carried by compactly supported paths or by a law absolutely continuous with respect to Wiener measure. -/
theorem main : (∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧ HasLimitMarginals μ) ∧
    ∀ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ → HasLimitMarginals μ →
      (¬ ∀ᵐ p : C(ℝ, ℝ) ∂μ, HasCompactSupport (p : ℝ → ℝ)) ∧
      ∀ W : Measure C(ℝ, ℝ), (∀ᵐ p ∂W, p 0 = 0) → ¬ μ ≪ W := by sorry

end OMA.S_mo_87098
