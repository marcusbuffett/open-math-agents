import Mathlib

/-!
# "Locally Nonplanar" graph

Source: https://mathoverflow.net/questions/322075
Credit: @marcusbuffett

The complete bipartite graph K(3,n), for n ≥ 7, is a counterexample.
The formal obstruction uses the necessary face data of a plane
embedding of a two-connected spanning subgraph. Each face has a simple
alternating boundary, every edge is counted twice in the boundaries,
and the face count includes the outer face. A missing edge must have
both endpoints in a face and be absent from its boundary.
-/

namespace OMA.S_mo_322075

theorem main :
    ∀ n : ℕ, 7 ≤ n →
      ¬ ∃ (edges : Finset (Fin 3 × Fin n)) (faces : ℕ)
        (left : Fin faces → Finset (Fin 3)) (right : Fin faces → Finset (Fin n))
        (boundary : Fin faces → Finset (Fin 3 × Fin n)),
        (∀ j : Fin n, 2 ≤ (edges.filter (fun e => e.2 = j)).card) ∧
        (∀ f, 2 ≤ (left f).card ∧ (left f).card = (right f).card ∧
          (boundary f).card = 2 * (left f).card ∧
          boundary f ⊆ (left f).product (right f)) ∧
        (∑ f, (boundary f).card) = 2 * edges.card ∧
        edges.card + 2 = (n + 3) + faces ∧
        (∀ e : Fin 3 × Fin n, e ∉ edges →
          ∃ f, e ∈ (left f).product (right f) \ boundary f) := by
  sorry

end OMA.S_mo_322075
