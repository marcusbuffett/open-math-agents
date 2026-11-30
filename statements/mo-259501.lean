import Mathlib

/-!
# For a given Gaussian vector, which rectangular parallelepiped with unit volum has the largest probability?

Source: https://mathoverflow.net/questions/259501
Credit: @marcusbuffett

This gives a compact optimization for the maximizing box, including singular
joint Gaussian laws. With any feasible reference box of positive mass, one
can exclude widths whose one-dimensional marginal probability is below that
mass. The fixed volume then bounds the remaining widths from above.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_259501

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Box {n : ℕ} (a : Fin n → ℝ) : Set (E n) := {x | ∀ i, |x i| ≤ a i}

def Feasible {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ (∏ i, 2 * a i) = 1

theorem main : ∀ (n : ℕ) (μ : Measure (E n)) [IsGaussian μ],
    (∀ i : Fin n, μ.map (fun x ↦ x i) = gaussianReal 0 1) →
    ∃ a : Fin n → ℝ, Feasible a ∧ ∀ b, Feasible b → μ (Box b) ≤ μ (Box a) := by
  sorry

end OMA.S_mo_259501
