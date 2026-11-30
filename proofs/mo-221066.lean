import OMAStatements.S_mo_221066
import Mathlib

open OMA.S_mo_221066
open scoped BigOperators Classical

private theorem entry_relabel {n : ℕ} (p : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) (ij : Fin n × Fin n) :
    entry (relabel p G) ij = entry G ((p.prodCongr p) ij) := rfl

private theorem edgeMass_relabel {n : ℕ} (p : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) : edgeMass (relabel p G) = edgeMass G := by
  unfold edgeMass
  simp_rw [entry_relabel]
  exact Equiv.sum_comp (p.prodCongr p) (entry G)

private theorem overlap_relabel {n : ℕ} (p q : Equiv.Perm (Fin n))
    (G H : SimpleGraph (Fin n)) :
    overlap (relabel p G) (relabel q H) = overlap G (relabel (p.symm.trans q) H) := by
  unfold overlap
  simp_rw [entry_relabel]
  let f := fun ij ↦ entry G ij *
    entry H (((p.symm.trans q).prodCongr (p.symm.trans q)) ij)
  rw [← Equiv.sum_comp (p.prodCongr p) f]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  simp [f, Equiv.prodCongr_apply]

private theorem matrixDistance_overlap {n : ℕ} (G H : SimpleGraph (Fin n)) :
    matrixDistance G H = (edgeMass G + edgeMass H) / 2 - overlap G H := by
  have pointwise (ij : Fin n × Fin n) :
      |entry G ij - entry H ij| = entry G ij + entry H ij - 2 * (entry G ij * entry H ij) := by
    unfold entry
    split <;> split <;> norm_num
  simp_rw [matrixDistance, pointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, edgeMass, overlap]
  ring

private theorem overlap_bounds {n : ℕ} (G H : SimpleGraph (Fin n)) :
    0 ≤ overlap G H ∧ overlap G H ≤ min (edgeMass G) (edgeMass H) := by
  constructor
  · apply Finset.sum_nonneg
    intro ij _
    unfold entry
    split <;> split <;> norm_num
  · apply le_min
    · apply Finset.sum_le_sum
      intro ij _
      unfold entry
      split <;> split <;> norm_num
    · apply Finset.sum_le_sum
      intro ij _
      unfold entry
      split <;> split <;> norm_num

private theorem editDistance_overlap {n : ℕ} (G H : SimpleGraph (Fin n)) :
    editDistance G H = (edgeMass G + edgeMass H) / 2 -
      (⨆ p : Equiv.Perm (Fin n), overlap G (relabel p H)) := by
  let c := (edgeMass G + edgeMass H) / 2
  have hd (p : Equiv.Perm (Fin n)) :
      matrixDistance G (relabel p H) = c - overlap G (relabel p H) := by
    rw [matrixDistance_overlap, edgeMass_relabel]
  unfold editDistance
  apply le_antisymm
  · have h : (⨆ p : Equiv.Perm (Fin n), overlap G (relabel p H)) ≤
        c - ⨅ p : Equiv.Perm (Fin n), matrixDistance G (relabel p H) := by
      apply ciSup_le
      intro p
      have hp := ciInf_le (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦
        matrixDistance G (relabel σ H))).bddBelow p
      rw [hd] at hp
      linarith
    change _ ≤ c - _
    linarith
  · apply le_ciInf
    intro p
    rw [hd]
    apply sub_le_sub_left
    exact le_ciSup (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦
      overlap G (relabel σ H))).bddAbove p

theorem OMA.solution : type_of% @OMA.S_mo_221066.main := by
  intro n Ω _ w G H p q hw _
  let high := fun ω ↦ ⨆ σ : Equiv.Perm (Fin n), overlap (G ω) (relabel σ (H ω))
  let chosen := fun ω ↦ overlap (relabel (p ω) (G ω)) (relabel (q ω) (H ω))
  have hgap (ω : Ω) : matrixDistance (relabel (p ω) (G ω)) (relabel (q ω) (H ω)) -
      editDistance (G ω) (H ω) = high ω - chosen ω := by
    rw [matrixDistance_overlap, editDistance_overlap, edgeMass_relabel, edgeMass_relabel]
    dsimp [high, chosen]
    ring
  simp_rw [hgap]
  refine ⟨rfl, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro ω _
    apply mul_nonneg (hw ω)
    apply sub_nonneg.mpr
    dsimp [high, chosen]
    rw [overlap_relabel]
    exact le_ciSup (Set.finite_range (fun σ : Equiv.Perm (Fin n) ↦
      overlap (G ω) (relabel σ (H ω)))).bddAbove _
  · apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    apply (sub_le_self _ (overlap_bounds _ _).1).trans
    apply ciSup_le
    intro σ
    have h := (overlap_bounds (G ω) (relabel σ (H ω))).2
    rwa [edgeMass_relabel] at h
