import Mathlib

/-! Source: https://mathoverflow.net/questions/337263 -/

namespace OMA.S_mo_337263

open scoped BigOperators

/-- A strictly positive categorical probability vector. -/
def PositiveCategorical (p : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- The negative Fisher gradient of the categorical objective
    `∑ i, p i * log (p i / q i)` on the probability simplex. -/
noncomputable def fisherDescent (q p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(p i * (Real.log (p i / q i) - ∑ j, p j * Real.log (p j / q j)))

/-- A linear functional on the square-root Fisher coordinates. -/
noncomputable def normalValue (a b c : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  a * Real.sqrt (p 0) + b * Real.sqrt (p 1) + c * Real.sqrt (p 2)

/-- For a three-state categorical posterior, the Fisher natural-gradient flow for reverse KL need not lie locally in a great circle. -/
theorem main : ∃ (q : Fin 3 → ℝ) (p : ℝ → Fin 3 → ℝ),
    PositiveCategorical q ∧ (∀ t, PositiveCategorical (p t)) ∧
    (∀ t i, HasDerivAt (fun s => p s i) (fisherDescent q (p t) i) t) ∧
    ∀ t₀ t₁ t₂ : ℝ, t₀ < t₁ → t₁ < t₂ →
      ∀ a b c : ℝ,
        normalValue a b c (p t₀) = 0 →
        normalValue a b c (p t₁) = 0 →
        normalValue a b c (p t₂) = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := by sorry

end OMA.S_mo_337263
