import Mathlib

/-!
# Edit distance vs. canonical adjacency matrix distance

Source: https://mathoverflow.net/questions/221066
Credit: @marcusbuffett

Take the entrywise `ℓ¹` norm, so half that norm counts undirected edits
in the chosen labeling. The law of the random graphs is unspecified.
The identity and bounds below apply to every joint law and to every
canonical labeling, including the labeling produced by Nauty.
-/

open scoped BigOperators Classical

namespace OMA.S_mo_221066

noncomputable def entry {n : ℕ} (G : SimpleGraph (Fin n)) (ij : Fin n × Fin n) : ℝ :=
  if G.Adj ij.1 ij.2 then 1 else 0

def relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) := G.comap p

noncomputable def edgeMass {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ ij, entry G ij

noncomputable def overlap {n : ℕ} (G H : SimpleGraph (Fin n)) : ℝ :=
  ∑ ij, entry G ij * entry H ij

noncomputable def matrixDistance {n : ℕ} (G H : SimpleGraph (Fin n)) : ℝ :=
  (∑ ij, |entry G ij - entry H ij|) / 2

noncomputable def editDistance {n : ℕ} (G H : SimpleGraph (Fin n)) : ℝ :=
  ⨅ p : Equiv.Perm (Fin n), matrixDistance G (relabel p H)

noncomputable def expectation {Ω : Type} [Fintype Ω] (w f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

theorem main : ∀ (n : ℕ) (Ω : Type) [Fintype Ω]
    (w : Ω → ℝ) (G H : Ω → SimpleGraph (Fin n))
    (p q : Ω → Equiv.Perm (Fin n)),
    (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
    let gap := fun ω ↦ matrixDistance (relabel (p ω) (G ω)) (relabel (q ω) (H ω)) -
      editDistance (G ω) (H ω)
    expectation w gap = expectation w (fun ω ↦
      (⨆ σ : Equiv.Perm (Fin n), overlap (G ω) (relabel σ (H ω))) -
      overlap (relabel (p ω) (G ω)) (relabel (q ω) (H ω))) ∧
    0 ≤ expectation w gap ∧
    expectation w gap ≤ expectation w (fun ω ↦ min (edgeMass (G ω)) (edgeMass (H ω))) := by
  sorry

end OMA.S_mo_221066
