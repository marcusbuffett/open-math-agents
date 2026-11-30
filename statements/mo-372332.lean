import Mathlib

/-!
# Can quotient space be isomorphically isometric to some closed subspace of original one?

Source: https://mathoverflow.net/questions/372332
Credit: @marcusbuffett

A sufficient condition is that the real Banach space is separable and
contains a linearly isometric copy of the space of real continuous
functions on Cantor space. Then every quotient by a closed subspace
embeds linearly isometrically as a closed subspace of the original
space. This includes quotients by every finite-dimensional subspace
in the revised question. The construction uses the weak-star dual
ball of the quotient and a continuous surjection onto it from Cantor
space.
-/

namespace OMA.S_mo_372332

open TopologicalSpace

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E],
      Nonempty (E →ₗᵢ[ℝ] C(ℕ → Bool, ℝ))) ∧
    (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      [SeparableSpace B], (C(ℕ → Bool, ℝ) →ₗᵢ[ℝ] B) →
      ∀ (M : Submodule ℝ B) [IsClosed (M : Set B)],
        ∃ N : Submodule ℝ B, IsClosed (N : Set B) ∧ Nonempty ((B ⧸ M) ≃ₗᵢ[ℝ] N)) := by
  sorry

end OMA.S_mo_372332
