import OMAStatements.S_mo_269334
import Mathlib

open Finset OMA.S_mo_269334

theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intro m n N E k
  let L := (univ : Finset ((Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)))).filter
    (fun labels => E ⊆ induced labels.1 labels.2)
  let cost := fun labels : (Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)) =>
    ((induced labels.1 labels.2 \ E).card : WithTop ℕ)
  change L.inf cost ≤ _ ↔ _
  constructor
  · intro h
    have hn : L.Nonempty := by
      by_contra! hn
      simp [hn] at h
    obtain ⟨⟨left, right⟩, hmem, hmin⟩ := L.exists_min_image cost hn
    have heq : L.inf cost = cost (left, right) :=
      le_antisymm (inf_le hmem) (Finset.le_inf hmin)
    have hE : E ⊆ induced left right := (mem_filter.mp hmem).2
    have hk : (induced left right \ E).card ≤ k := by
      rw [heq] at h
      exact WithTop.coe_le_coe.mp h
    refine ⟨induced left right, fun i => univ.filter (fun a => i ∈ left a),
      fun i => univ.filter (fun b => i ∈ right b), hE, hk, ?_⟩
    ext ⟨a, b⟩
    simp [induced, Finset.Nonempty]
  · rintro ⟨F, A, B, hE, hk, hF⟩
    let left := fun a => univ.filter (fun i => a ∈ A i)
    let right := fun b => univ.filter (fun i => b ∈ B i)
    have heq : induced left right = F := by
      rw [hF]
      ext ⟨a, b⟩
      simp [induced, left, right, Finset.Nonempty]
    have hmem : (left, right) ∈ L := mem_filter.mpr ⟨mem_univ _, by simpa [heq] using hE⟩
    exact (inf_le hmem).trans (WithTop.coe_le_coe.mpr (by simpa [heq] using hk))
