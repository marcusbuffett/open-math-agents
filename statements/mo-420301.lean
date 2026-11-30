import Mathlib

/-!
# Maximum number of cycles on regular graphs

Source: https://mathoverflow.net/questions/420301
Credit: @marcusbuffett

An upper bound for every length k ≥ 3 in a finite d-regular simple graph:
the number of unoriented simple k-cycles is at most n d^(k-1).
The count identifies cycles that have the same undirected edge set.
-/

namespace OMA.S_mo_420301
variable {V : Type}

def Cycle (G : SimpleGraph V) (k : ℕ) :=
  {f : Fin k ↪ V // ∀ i, G.Adj (f i) (f (finRotate k i))}

def cycleEdges (G : SimpleGraph V) (k : ℕ) (c : Cycle G k) : Set (Sym2 V) :=
  Set.range fun i : Fin k ↦ s(c.val i, c.val (finRotate k i))

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k : ℕ) (hk : 3 ≤ k) (hG : ∀ v, G.degree v = d),
    Nat.card (Set.range (cycleEdges G k)) ≤ Fintype.card V * d ^ (k - 1) := by
  sorry

end OMA.S_mo_420301
