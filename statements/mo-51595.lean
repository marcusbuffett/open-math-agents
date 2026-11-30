import Mathlib

/-!
# Breaking frustrated loops in list coloring problem

Source: https://mathoverflow.net/questions/51595
Credit: @marcusbuffett

A cycle is counted once by its undirected edge set. With a budget of k
vertices, taking a vertex that breaks the most additional frustrated
cycles at each step gives the finite-budget maximum-coverage guarantee.
This is an algorithm on the enumerated family of frustrated cycles.
-/

namespace OMA.S_mo_51595

open SimpleGraph

def verticesOf {V : Type} [Fintype V] [DecidableEq V]
    (c : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ c, v ∈ e)

noncomputable def frustrated {V Colors : Type} [Fintype V] [DecidableEq V] [DecidableEq Colors]
    (G : SimpleGraph V) (lists : V → Finset Colors) : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun c =>
    (∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.edges.toFinset = c) ∧
    ¬ ∃ label : V → Colors, (∀ v ∈ verticesOf c, label v ∈ lists v) ∧
      (∀ u ∈ verticesOf c, ∀ v ∈ verticesOf c, G.Adj u v → label u ≠ label v)

def broken {V : Type} [Fintype V] [DecidableEq V] (cycles : Finset (Finset (Sym2 V)))
    (deleted : Finset V) : Finset (Finset (Sym2 V)) :=
  cycles.filter (fun c => ∃ v ∈ deleted, v ∈ verticesOf c)

theorem main :
    ∀ (V Colors : Type) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq Colors]
      (G : SimpleGraph V) (lists : V → Finset Colors) (k : ℕ), 0 < k →
      let cycles := frustrated G lists
      ∃ chosen : ℕ → Finset V, chosen 0 = ∅ ∧ (chosen k).card ≤ k ∧
        (∀ t, ∃ v : V, chosen (t + 1) = insert v (chosen t) ∧
          ∀ w : V,
            (broken cycles (insert w (chosen t))).card ≤ (broken cycles (chosen (t + 1))).card) ∧
        ∀ other : Finset V, other.card ≤ k →
          (1 - (1 - (1 : ℝ) / k) ^ k) * (broken cycles other).card ≤
            ((broken cycles (chosen k)).card : ℝ) := by
  sorry

end OMA.S_mo_51595
