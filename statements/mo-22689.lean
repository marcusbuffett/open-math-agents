import Mathlib

/-!
# Dynamic programming principle (DPP)

Source: https://mathoverflow.net/questions/22689
Credit: @marcusbuffett
-/

namespace OMA.S_mo_22689

open scoped BigOperators

open MeasureTheory

/-- Costs of whole controls can be evaluated by first choosing the law of the
state at the intermediate stopping time, then measurably pasting a member of
a countable family of continuation controls. The family must determine the
continuation value, and the continuation costs must be uniformly bounded. -/
theorem main : ∀ (A X : Type*) [Nonempty A] [MeasurableSpace X]
    (μ : A → Measure X) [∀ a, IsProbabilityMeasure (μ a)]
    (cost : ℕ → X → ℝ) (C : ℝ) (_ : ∀ j, Measurable (cost j))
    (_ : ∀ j x, 0 ≤ cost j x ∧ cost j x ≤ C),
    let V := fun x => ⨅ j, cost j x
    (∀ ε : ℝ, 0 < ε → ∃ select : X → ℕ, Measurable select ∧
      ∀ x, cost (select x) x < V x + ε) ∧
    (⨅ (a : A) (select : {f : X → ℕ // Measurable f}),
        ∫ x, cost (select.val x) x ∂μ a) =
      ⨅ a : A, ∫ x, V x ∂μ a := by
  sorry

end OMA.S_mo_22689
