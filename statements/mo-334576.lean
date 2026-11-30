import Mathlib

/-!
# Difference Between Total Least Squares Plane and Plane Orthogonal to Principal Axis of Inertia Tensor

Source: https://mathoverflow.net/questions/334576
Credit: @marcusbuffett

For unit masses at the data points, use the axis through the centroid
with maximal moment of inertia. The two methods have exactly the same
set of optimal planes, including when the maximal principal moment is
repeated. A plane with unit normal u and offset r has squared orthogonal
residual (⟪p, u⟫ - r)² at p.
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_334576

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def center (P : Finset E) : E :=
  ((P.card : ℝ)⁻¹) • ∑ p ∈ P, p

noncomputable def squaredError (P : Finset E) (u : E) (r : ℝ) : ℝ :=
  ∑ p ∈ P, (⟪p, u⟫ - r) ^ 2

noncomputable def inertia (P : Finset E) (u : E) : ℝ :=
  ∑ p ∈ P, (‖p - center P‖ ^ 2 - ⟪p - center P, u⟫ ^ 2)

theorem main : ∀ (P : Finset E), P.Nonempty → ∀ (u : E) (r : ℝ), ‖u‖ = 1 →
    ((∀ v : E, ‖v‖ = 1 → ∀ s : ℝ, squaredError P u r ≤ squaredError P v s) ↔
      r = ⟪center P, u⟫ ∧ ∀ v : E, ‖v‖ = 1 → inertia P v ≤ inertia P u) := by
  sorry

end OMA.S_mo_334576
