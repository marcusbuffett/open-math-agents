import Mathlib

/-!
# A geometric rank of Riemannian manifolds

Source: https://mathoverflow.net/questions/314531
Credit: @marcusbuffett

Both geometric ranks are one. Model the round odd sphere as the unit
sphere in complex Euclidean space, viewed as a real inner product space.
The Gauss formula for the round metric identifies the sectional-curvature
numerator with the Gram determinant of the spanning tangent vectors.
Smooth tangent fields are represented by smooth ambient extensions.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_314531

noncomputable abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

def Admits (n k : ℕ) : Prop :=
  letI : InnerProductSpace ℝ (E n) := InnerProductSpace.complexToReal
  ∃ V : Fin k → E n → E n,
    (∀ i, ContDiff ℝ ⊤ (V i)) ∧
    ∀ x : E n, ‖x‖ = 1 →
      (∀ i, ⟪x, V i x⟫_ℝ = 0) ∧ LinearIndependent ℝ (fun i => V i x) ∧
      ∀ i j, i ≠ j →
        ‖V i x‖ ^ 2 * ‖V j x‖ ^ 2 - ⟪V i x, V j x⟫_ℝ ^ 2 = 0

theorem main :
    IsGreatest {k : ℕ | Admits 2 k} 1 ∧ IsGreatest {k : ℕ | Admits 4 k} 1 := by
  sorry

end OMA.S_mo_314531
