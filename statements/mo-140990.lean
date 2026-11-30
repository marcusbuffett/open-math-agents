import Mathlib

/-!
# Which cocompact subgroups of G do contain a cocompact normal subgroup of G?

Source: https://mathoverflow.net/questions/140990
Credit: @marcusbuffett

The criterion uses one compact set of representatives simultaneously
for all conjugates of the given subgroup. The second assertion asks for
a proper normal cocompact subgroup in a noncompact, nonabelian example.
-/

namespace OMA.S_mo_140990

theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] (H : Subgroup G),
      (∃ N : Subgroup G, N.Normal ∧ N ≤ H ∧ CompactSpace (G ⧸ N)) ↔
        ∃ K : Set G, IsCompact K ∧
          ∀ g : G, ∃ k ∈ K, ∀ x : G, x * (k⁻¹ * g) * x⁻¹ ∈ H) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ ¬ CompactSpace G ∧
        (∃ x y : G, x * y ≠ y * x) ∧
        ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ CompactSpace (G ⧸ N)) := by
  sorry

end OMA.S_mo_140990
