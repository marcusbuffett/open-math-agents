import Mathlib

/-!
# Optimization over Spectral Laplacian in cycles and trees

Source: https://mathoverflow.net/questions/132405
Credit: @marcusbuffett

The epigraph of the sum of the largest k eigenvalues of a real
symmetric matrix has an exact semidefinite formulation. In particular
this gives the objective for the Laplacian of any simple cycle or tree.
The simultaneous constraints encode the maximum over a finite family
of candidates. For the minimum one takes the least of the separate
semidefinite optima.
-/

namespace OMA.S_mo_132405

open Matrix

noncomputable def topSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) : ℝ :=
  ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)

noncomputable def laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) : Matrix ι ι ℝ := by
  classical
  exact G.lapMatrix ℝ

noncomputable def graphObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) {k : ℕ} (hk : k ≤ Fintype.card ι) : ℝ := by
  classical
  exact topSum (G.isHermitian_lapMatrix ℝ) hk

def feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ℕ) (z t : ℝ) (Z : Matrix ι ι ℝ) : Prop :=
  Z.PosSemidef ∧ (Z - (M - t • 1)).PosSemidef ∧ (k : ℝ) * t + Z.trace ≤ z

theorem main :
    ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
      (G : α → SimpleGraph ι) (k : ℕ) (hk : k ≤ Fintype.card ι) (z : ℝ),
      let objective := fun a => graphObjective (G a) hk
      let certificate := fun a => feasible (laplacian (G a)) k z
      ((∀ a, objective a ≤ z) ↔ ∃ (t : α → ℝ) (Z : α → Matrix ι ι ℝ),
        ∀ a, certificate a (t a) (Z a)) ∧
      ((∃ a, objective a ≤ z) ↔ ∃ (a : α) (t : ℝ) (Z : Matrix ι ι ℝ),
        certificate a t Z) := by
  sorry

end OMA.S_mo_132405
