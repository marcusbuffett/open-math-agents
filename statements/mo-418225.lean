import Mathlib

/-!
# Question about adjoint orbits

Source: https://mathoverflow.net/questions/418225
Credit: @marcusbuffett

Both uniqueness claims fail in SO(3). For its Cartan decomposition the
compact part is all of the skew-symmetric Lie algebra and the other
part is zero. For the involution question, conjugation by the rotation
diag(-1,-1,1) supplies a nontrivial involution of the same group.
-/

namespace OMA.S_mo_418225

open Matrix

abbrev M₃ := Matrix (Fin 3) (Fin 3) ℝ

def orbit (X : M₃) : Set M₃ :=
  (fun g : M₃ => g * X * gᵀ) '' (specialOrthogonalGroup (Fin 3) ℝ : Set M₃)

def Suitable (S : Set M₃) (k p : Set M₃) (ab : M₃ × M₃) : Prop :=
  ab.1 ∈ k ∧ ab.2 ∈ p ∧ Commute ab.1 ab.2 ∧ orbit (ab.1 + ab.2) = S

theorem main :
    ∃ (X θ : M₃),
      Xᵀ = -X ∧ θ ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ θ * θ = 1 ∧
      IsClosed (orbit X) ∧
      (¬ ∃! ab : M₃ × M₃, Suitable (orbit X) {A | Aᵀ = -A} {0} ab) ∧
      (¬ ∃! ab : M₃ × M₃,
        Suitable (orbit X)
          {A | Aᵀ = -A ∧ θ * A * θᵀ = A}
          {A | Aᵀ = -A ∧ θ * A * θᵀ = -A} ab) := by
  sorry

end OMA.S_mo_418225
