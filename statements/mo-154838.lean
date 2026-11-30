import Mathlib

/-! Source: https://mathoverflow.net/questions/154838 -/

namespace OMA.S_mo_154838

open Filter UniformSpace
open scoped Uniformity Topology

/-- Weil's entourage consists of pairs whose second point is in the right coset of the first. -/
def entourage {G : Type} [Group G] (V : Subgroup G) : Set (G × G) :=
  {p | p.2 * p.1⁻¹ ∈ V}

/-- Hall’s coset relations form a basis for a separated uniformity. The Cauchy condition means eventual membership in a single right coset of each basis subgroup. -/
theorem main : ∀ (G I : Type) [Group G] [Nonempty I] (V : I → Subgroup G),
    (∀ g : G, (∀ i, g ∈ V i) → g = 1) →
    (∀ i j, ∃ k, V k = V i ⊓ V j) →
    (∀ i, ∃ j, (V j).Normal ∧ V j ≤ V i) →
    ∃ U : UniformSpace G,
      letI : UniformSpace G := U
      IsTopologicalGroup G ∧
      (𝓤 G).HasBasis (fun _ : I => True) (entourage ∘ V) ∧
      IsUniformEmbedding (fun g : G => (g : Completion G)) ∧
      DenseRange (fun g : G => (g : Completion G)) ∧
      (∀ u : ℕ → G, CauchySeq u ↔
        ∀ i, ∃ N, ∀ m n, N ≤ m → N ≤ n → u n * (u m)⁻¹ ∈ V i) ∧
      (∀ u : ℕ → G, CauchySeq u →
        ∃ x : Completion G, Tendsto (fun n => (u n : Completion G)) atTop (𝓝 x)) := by sorry

end OMA.S_mo_154838
