import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1810_05317

/-- Theorem 3.2 of Iain Beaton, Jason I. Brown, and Ben Cameron,
*Independence Equivalence Classes of Paths and Cycles*
(https://arxiv.org/abs/1810.05317). Inclusion-exclusion counts independent
triples from the number of unordered edges, the degree sequence, and the
number of triangles. The equality is rearranged over natural numbers. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let n := Fintype.card V
      let edges := (Finset.univ.powersetCard 2 : Finset (Finset V)).filter
        (fun (s : Finset V) => G.IsClique (s : Set V))
      let triples := (Finset.univ.powersetCard 3 : Finset (Finset V))
      let triangles := triples.filter (fun (s : Finset V) => G.IsClique (s : Set V))
      let independent := triples.filter (fun (s : Finset V) => G.IsIndepSet (s : Set V))
      independent.card + edges.card * (n - 2) + triangles.card =
        n.choose 3 + ∑ v : V, (G.degree v).choose 2 := by
  sorry

end OMA.S_arxiv_1810_05317
