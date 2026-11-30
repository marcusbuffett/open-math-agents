import Mathlib

/-! Source: https://mathoverflow.net/questions/506763 -/

namespace OMA.S_mo_506763

open Set

/-- A positive interior denominator that vanishes on the boundary and decays slowly enough. -/
def DominatingDenominator {X : Type} [TopologicalSpace X] {J : ℕ}
    (Ω : Set X) (η : Fin J → X → ℝ) (φ : X → ℝ) : Prop :=
  ContinuousOn φ (closure Ω) ∧
    (∀ x ∈ Ω, 0 < φ x) ∧
    (∀ x ∈ closure Ω \ Ω, φ x = 0) ∧
    (∀ j, ∀ x ∈ Ω, |η j x| ≤ φ x ^ 2)

/-- A positive denominator that vanishes on the boundary and whose square dominates the eigenfunctions makes their quotients continuous up to the boundary. -/
theorem main : ∀ {X : Type} [MetricSpace X] (Ω : Set X) (J : ℕ) (η : Fin J → X → ℝ),
    IsOpen Ω →
    (∀ j, ContinuousOn (η j) (closure Ω)) →
    (∀ j, ∀ x ∈ closure Ω \ Ω, η j x = 0) →
    (∃ φ, DominatingDenominator Ω η φ) ∧
    ∀ φ, DominatingDenominator Ω η φ →
      ∀ j, ContinuousOn (fun x => η j x / φ x) (closure Ω) ∧
        ∀ x ∈ closure Ω \ Ω, η j x / φ x = 0 := by sorry

end OMA.S_mo_506763
