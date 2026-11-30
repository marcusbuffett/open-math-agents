import Mathlib

/-!
# Probability measures on $L^p$

Source: https://mathoverflow.net/questions/150441
Credit: @marcusbuffett

For every exponent, the precomposition action admits a stationary ergodic
probability measure. The assertion holds for any measurable structure on
the function space with measurable singletons, in particular its Borel structure.
-/

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace OMA.S_mo_150441

theorem main : ∀ (X G : Type) [MeasurableSpace X] [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [MulAction G X] (μ : Measure X) (p : ℝ≥0∞)
    (mp : ∀ g : G, MeasurePreserving (fun x : X ↦ g • x) μ μ)
    (_hμ : ∀ A : Set X, MeasurableSet A →
      (∀ g : G, μ (A ∆ ((fun x : X ↦ g • x) ⁻¹' A)) = 0) → μ A = 0 ∨ μ Aᶜ = 0)
    [MeasurableSpace (Lp ℝ p μ)] [MeasurableSingletonClass (Lp ℝ p μ)],
    ∃ ν : Measure (Lp ℝ p μ), IsProbabilityMeasure ν ∧
      (∀ g : G, ν.map (Lp.compMeasurePreserving (fun x : X ↦ g • x) (mp g)) = ν) ∧
      ∀ A : Set (Lp ℝ p μ), MeasurableSet A →
        (∀ g : G, ν (A ∆ ((Lp.compMeasurePreserving (fun x : X ↦ g • x) (mp g)) ⁻¹' A)) = 0) →
        ν A = 0 ∨ ν Aᶜ = 0 := by
  sorry

end OMA.S_mo_150441
