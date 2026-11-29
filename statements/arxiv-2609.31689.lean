import Mathlib

namespace OMA.S_arxiv_2609_31689

open Polynomial

/-- The unit-circle design condition in complex coordinates. -/
def IsCircleDesign {N : ℕ} (z : Fin N → ℂ) (t : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ t → ∑ j, z j ^ k = 0

/-- A rotated regular N-gon has as its vertices the roots of X^N - a for a unit complex a. -/
def IsRegularPolygon {N : ℕ} (z : Fin N → ℂ) : Prop :=
  ∃ a : ℂ, ‖a‖ = 1 ∧ (∏ j, (X - C (z j))) = X ^ N - C a

/--
Shalender Singh and Vishnu Priya Singh Parmar, *Finite-defect rigidity
and the minimum spherical 4-design on the two-sphere*, Proposition 6.9
(https://arxiv.org/abs/2609.31689).

For m ≥ 1 an equal-weight 2m-design on the unit circle with 2m+2
points is a regular polygon. A regular (2m+2)-gon is a (2m+1)-design.
-/
theorem main : ∀ (m : ℕ), 1 ≤ m → ∀ z : Fin (2 * m + 2) → ℂ,
    Function.Injective z → (∀ j, ‖z j‖ = 1) →
    (IsCircleDesign z (2 * m) → IsRegularPolygon z) ∧
    (IsRegularPolygon z → IsCircleDesign z (2 * m + 1)) := by sorry

end OMA.S_arxiv_2609_31689
