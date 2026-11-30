import Mathlib

/-!
# Fixed point set with non-empty interior

Source: https://mathoverflow.net/questions/302412
Credit: @marcusbuffett

The fixed-point set has nonempty interior exactly when the transporters
taking the subgroup into the point stabilizer contain a nonempty open
set in the group. Such fixed-point sets occur for effective actions of
infinite compact separable metrizable groups. In the example the
stabilizer of one letter in the first factor of a countable product of
three-letter permutation groups fixes an open part of the coset space.
-/

namespace OMA.S_mo_302412

open Set TopologicalSpace

def fixedCosets {G : Type} [Group G] (H K : Subgroup G) : Set (G ⧸ H) :=
  {x | ∀ k ∈ K, k • x = x}

def transporter {G : Type} [Group G] (H K : Subgroup G) : Set G :=
  {g | ∀ k ∈ K, g⁻¹ * k * g ∈ H}

theorem main :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H K : Subgroup G),
      (interior (fixedCosets H K)).Nonempty ↔ (interior (transporter H K)).Nonempty) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : Infinite G) (_ : CompactSpace G)
      (_ : SeparableSpace G) (_ : MetrizableSpace G) (H K : Subgroup G),
      IsClosed (H : Set G) ∧ H.normalCore = ⊥ ∧ IsClosed (K : Set G) ∧ K ≠ ⊥ ∧
      (interior (fixedCosets H K)).Nonempty) := by
  sorry

end OMA.S_mo_302412
