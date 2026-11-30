import Mathlib

/-!
# Can a non-compact manifold become compact by cutting it?

Source: https://mathoverflow.net/questions/349727
Credit: @marcusbuffett

Cutting a noncompact manifold along a two-sided surface cannot produce a
compact space, since gluing its boundary copies recovers the original space.
In a boundaryless double obtained by gluing both boundary copies, removing
one seam leaves a connected space: each cut-open copy is connected up to
the other boundary, and the two copies meet there. The statement uses
topological gluing data, which apply independently of smoothness.
-/

namespace OMA.S_mo_349727

open Set

theorem main :
    (∀ {Cut Original : Type} [TopologicalSpace Cut] [TopologicalSpace Original]
      (glue : Cut → Original), Continuous glue → Function.Surjective glue →
      ¬ IsCompact (univ : Set Original) → ¬ IsCompact (univ : Set Cut)) ∧
    (∀ {Cut Double : Type} [TopologicalSpace Cut] [TopologicalSpace Double]
      (interior right : Set Cut) (copy₁ copy₂ : Cut → Double) (seam : Set Double),
      IsConnected interior → right ⊆ closure interior → right.Nonempty →
      Continuous copy₁ → Continuous copy₂ →
      (∀ x ∈ right, copy₁ x = copy₂ x) →
      seamᶜ = copy₁ '' (interior ∪ right) ∪ copy₂ '' (interior ∪ right) →
      IsConnected seamᶜ) := by
  sorry

end OMA.S_mo_349727
