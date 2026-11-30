import OMAStatements.S_mo_468146
import Mathlib

open OMA.S_mo_468146

private def selected {n : ℕ} (S : Finset (Fin n)) (x : Binary n) :=
  (blocks S).filter (fun B ↦ x B = true)

private theorem weighted_selected {n : ℕ} {S : Finset (Fin n)} {R : Type} [AddCommMonoid R]
    (x : Binary n) (w : Finset (Fin n) → R) :
    weighted S x w = ∑ B ∈ selected S x, w B := by
  rw [selected, Finset.sum_filter]
  rfl

private theorem weighted_cover {n : ℕ} {S : Finset (Fin n)} (x : Binary n) (a : Fin n) :
    weighted S x (fun B ↦ if a ∈ B then (1 : ℕ) else 0) = 1 ↔
      ∃! B, B ∈ selected S x ∧ a ∈ B := by
  rw [weighted_selected, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change ((selected S x).filter fun B ↦ a ∈ B).card = 1 ↔ _
  rw [Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter]

private theorem selected_count {n : ℕ} {S : Finset (Fin n)} (x : Binary n) :
    weighted S x (fun _ ↦ (1 : ℕ)) = (selected S x).card := by
  simp [weighted_selected]

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro n S g cost utility budget value
  constructor
  · rintro ⟨P, hg, hc, hv⟩
    let x : Binary n := fun B ↦ decide (B ∈ P.parts)
    have hvalid : valid S x := by
      intro B hB
      have hm : B ∈ P.parts := of_decide_eq_true hB
      exact Finset.mem_erase.mpr
        ⟨P.ne_empty hm, Finset.mem_powerset.mpr (P.le hm)⟩
    have hsel : selected S x = P.parts := by
      ext B
      simp only [selected, Finset.mem_filter, x, decide_eq_true_eq]
      exact ⟨And.right, fun h ↦ ⟨hvalid B (by simp [x, h]), h⟩⟩
    refine ⟨x, hvalid, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [weighted_cover, hsel]
      exact P.existsUnique_mem ha
    · rwa [selected_count, hsel]
    · rwa [weighted_selected, hsel]
    · rwa [weighted_selected, hsel]
  · rintro ⟨x, _, hcover, hg, hc, hv⟩
    have hs (B : Finset (Fin n)) (hB : B ∈ selected S x) : B ⊆ S :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2
    have hne : ∅ ∉ selected S x := by
      simp [selected, blocks]
    let P : Finpartition S := Finpartition.ofExistsUnique (selected S x) hs
      (fun a ha ↦ (weighted_cover x a).mp (hcover a ha)) hne
    refine ⟨P, ?_, ?_, ?_⟩
    · exact (selected_count x).symm.trans hg
    · simpa [P, weighted_selected] using hc
    · simpa [P, weighted_selected] using hv
