import Mathlib

/-!
# Intersection of certain parabolic subgroups in $G$

Source: https://mathoverflow.net/questions/423901
Credit: @marcusbuffett

The intersection is empty. Opposite proper parabolics are distinct.
The given conjugacy and the involution make the left translate of the
minus parabolic a right coset of the plus parabolic. These subgroup facts
suffice, independently of the ambient algebraic group's type.
-/

open Set

namespace OMA.S_mo_423901

theorem main : ∀ (G : Type) [Group G] (Pminus Pplus : Subgroup G) (w₀ : G),
    Pminus ≠ Pplus → w₀⁻¹ = w₀ →
    (↑Pplus : Set G) = (fun p : G ↦ w₀ * p * w₀) '' (Pminus : Set G) →
    (Pplus : Set G) ∩ ((fun p : G ↦ w₀ * p) '' (Pminus : Set G)) = ∅ := by
  sorry

end OMA.S_mo_423901
