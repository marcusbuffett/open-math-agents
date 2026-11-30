import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Definition of 'Koszul Ring' (in BGS)

Source: https://mathoverflow.net/questions/178624
Credit: @marcusbuffett
-/

namespace OMA.S_mo_178624

open scoped BigOperators

open DirectSum

/-- The usual regular module on the degree-zero ring is pulled back along
the degree-zero projection. The kernel is the positive-degree ideal. The
two readings of semisimplicity of the degree-zero module coincide. -/
theorem main :
    ∀ (A : Type*) [Ring A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜],
      let π := GradedRing.projZeroRingHom' 𝒜
      letI : Module A (𝒜 0) := Module.compHom (𝒜 0) π
      (∀ (i : ℕ) (a : A), 0 < i → a ∈ 𝒜 i → ∀ b : 𝒜 0, a • b = 0) ∧
      (∃ e : (RingCon.ker π).Quotient ≃+* 𝒜 0,
        ∀ a : A, e ((RingCon.ker π).mk' a) = π a) ∧
      (IsSemisimpleModule A (𝒜 0) ↔ IsSemisimpleModule (𝒜 0) (𝒜 0)) := by
  sorry

end OMA.S_mo_178624
