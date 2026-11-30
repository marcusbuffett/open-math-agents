import Mathlib

/-!
# Derivative of a representation

Source: https://mathoverflow.net/questions/387194
Credit: @marcusbuffett
-/

namespace OMA.S_mo_387194

open scoped BigOperators

open scoped Manifold

universe u₁ u₂ u₃ u₄ u₅ u₆

/-- The derivative at the identity is the Lie algebra action of the representation.
The tangent vector to the inverse of the original map is brought to the identity
by left translation before applying that action. -/
theorem main : ∀
    (E : Type u₁) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : Type u₂) [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
    (G : Type u₃) [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I 1 G]
    (F : Type u₄) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : Type u₅) [TopologicalSpace K] (J : ModelWithCorners ℂ F K)
    (M : Type u₆) [TopologicalSpace M] [ChartedSpace K M]
    (A : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    (ρ : G →* A) (_hρ : MDifferentiable I (𝓘(ℂ, A)) ρ)
    (s : M → G) (z : M) (_ : MDifferentiableAt J I (fun w => (s w)⁻¹) z)
    (v : TangentSpace J z),
    ρ (s z) * (show A from mfderiv J (𝓘(ℂ, A)) (fun w => ρ ((s w)⁻¹)) z v) =
      mfderiv I (𝓘(ℂ, A)) ρ (1 : G)
        (mfderiv J I (fun w => s z * (s w)⁻¹) z v) := by
  sorry

end OMA.S_mo_387194
