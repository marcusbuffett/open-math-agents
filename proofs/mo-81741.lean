import OMAStatements.S_mo_81741
import Mathlib

open OMA.S_mo_81741

open scoped BigOperators Matrix

private theorem loss_eq {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℂ)
    (p : Equiv.Perm (Fin n)) :
    loss T B p =
      (∑ i, ∑ j, Complex.normSq (T i j)) + (∑ i, ∑ j, Complex.normSq (B i j)) -
        2 * score T B p := by
  have hb : (∑ i, ∑ j, Complex.normSq (B (p i) (p j))) =
      ∑ i, ∑ j, Complex.normSq (B i j) := by
    have hj (i : Fin n) : (∑ j, Complex.normSq (B (p i) (p j))) =
        ∑ j, Complex.normSq (B (p i) j) :=
      Equiv.sum_comp p (fun j => Complex.normSq (B (p i) j))
    simp_rw [hj]
    exact Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (B i j))
  simp only [loss, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hb, score, Complex.star_def]

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B _ _
  let T := Q * B * Qᵀ
  have h (p q : Equiv.Perm (Fin n)) :
      loss T B p ≤ loss T B q ↔ score T B q ≤ score T B p := by
    rw [loss_eq, loss_eq]
    constructor <;> intro hp <;> linarith
  refine ⟨?_, h, ?_⟩
  · intro p
    have hp : (p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ) = B.submatrix p p := by
      rw [Matrix.transpose_permMatrix]
      change p.toPEquiv.toMatrix * B * (p⁻¹ : Equiv.Perm (Fin n)).toPEquiv.toMatrix = _
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      rfl
    rw [hp]
    rfl
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (score T B)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact ⟨p, fun q => (h p q).2 (hp q (Finset.mem_univ q))⟩
