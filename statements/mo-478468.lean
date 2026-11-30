import Mathlib

/-! Source: https://mathoverflow.net/questions/478468 -/

namespace OMA.S_mo_478468

open MeasureTheory Set
open scoped ENNReal

/-- A Borel sigma-ideal is contained in a probability null ideal exactly when some probability measure is uniformly bounded away from one on it. -/
theorem main : ∀ {X : Type} [MeasurableSpace X] (𝓘 : Set (Set X)),
    ∅ ∈ 𝓘 →
    (∀ s ∈ 𝓘, MeasurableSet s) →
    (∀ s ∈ 𝓘, ∀ t ⊆ s, MeasurableSet t → t ∈ 𝓘) →
    (∀ s : ℕ → Set X, (∀ n, s n ∈ 𝓘) → (⋃ n, s n) ∈ 𝓘) →
    ((∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ s ∈ 𝓘, ν s = 0) ↔
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∃ c : ℝ≥0∞, c < 1 ∧ ∀ s ∈ 𝓘, μ s ≤ c) := by sorry

end OMA.S_mo_478468
