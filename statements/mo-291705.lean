import Mathlib

/-!
# Bounds on degrees of minors obtained by edge contractions of regular graphs

Source: https://mathoverflow.net/questions/291705
Credit: @marcusbuffett

A cubic family of arbitrarily large order has maximum intermediate
degree at most four, retaining parallel edges and deleting loops.
On a cycle of length divisible by four, add the matching formed by
joining positions 0 to 2 and 1 to 3 in each consecutive block of four.
Contract an increasing prefix of the cycle along its successive edges.
Each degree is an edge count across the cut of a contracted vertex.
-/

namespace OMA.S_mo_291705

def next (N a : ℕ) : ℕ := if a + 1 < N then a + 1 else 0

def matchStarts (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun a => a % 4 < 2)

def Crosses (k a b : ℕ) : Prop := (a < k ∧ k ≤ b) ∨ (b < k ∧ k ≤ a)

instance (k a b : ℕ) : Decidable (Crosses k a b) := by unfold Crosses; infer_instance

def degree (N x : ℕ) : ℕ :=
  ((Finset.range N).filter (fun a => a = x ∨ next N a = x)).card +
    ((matchStarts N).filter (fun a => a = x ∨ a + 2 = x)).card

def prefixDegree (N k : ℕ) : ℕ :=
  ((Finset.range N).filter (fun a => Crosses k a (next N a))).card +
    ((matchStarts N).filter (fun a => Crosses k a (a + 2))).card

theorem main :
    ∀ N : ℕ, 4 ≤ N → N % 4 = 0 →
      (∀ x < N, degree N x = 3) ∧
      (∀ k < N, k + 1 < N → next N k = k + 1) ∧
      (∀ k ≤ N, prefixDegree N k ≤ 4) := by
  sorry

end OMA.S_mo_291705
