import OMAStatements.S_mo_413049
import Mathlib

open Set OMA.S_mo_413049

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g _ hD hcompact hsub hf hg hboundary
  let gap := modulusGap f g
  let δ := sInf (gap '' frontier D)
  have hcont : ContinuousOn gap (closure D) :=
    ((hf.continuousOn.mono hsub).norm.sub (hg.continuousOn.mono hsub).norm)
  have hpositive : ∀ z ∈ frontier D, 0 < gap z :=
    fun z hz => sub_pos.mpr (hboundary z hz)
  have hcompactFrontier : IsCompact (frontier D) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hmin (h : (frontier D).Nonempty) : ∃ z ∈ frontier D, gap z = δ := by
    obtain ⟨z, hz, hm⟩ := hcompactFrontier.exists_isMinOn h
      (hcont.mono frontier_subset_closure)
    refine ⟨z, hz, le_antisymm ?_ ?_⟩
    · exact le_csInf (h.image gap) (by rintro _ ⟨p, hp, rfl⟩; exact hm hp)
    · exact csInf_le ⟨gap z, by rintro _ ⟨p, hp, rfl⟩; exact hm hp⟩ ⟨z, hz, rfl⟩
  have hδ : 0 ≤ δ := by
    by_cases h : (frontier D).Nonempty
    · obtain ⟨z, hz, hzδ⟩ := hmin h
      exact hzδ ▸ (hpositive z hz).le
    · simp [δ, Set.not_nonempty_iff_eq_empty.mp h]
  have hclosed : IsClosed (localization D f g) := by
    change IsClosed (closure D ∩ gap ⁻¹' Iic (δ / 2))
    apply (isClosed_closure.inter_preimage_val_iff).mp
    exact isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
  refine ⟨hcompact.of_isClosed_subset hclosed (fun _ hz => hz.1), ?_, ?_⟩
  · rintro z ⟨hz, hzg⟩
    by_contra h
    have hzfr : z ∈ frontier D := ⟨hz, by rwa [hD.interior_eq]⟩
    obtain ⟨p, hp, hpδ⟩ := hmin ⟨z, hzfr⟩
    have hp0 := hpositive p hp
    have hle : δ ≤ gap z :=
      csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact (hpositive q hq).le⟩ ⟨z, hzfr, rfl⟩
    change gap z ≤ δ / 2 at hzg
    linarith
  · intro z hz hzero
    have heq : f z = -g z := eq_neg_of_add_eq_zero_left hzero
    refine ⟨subset_closure hz, ?_⟩
    change ‖f z‖ - ‖g z‖ ≤ δ / 2
    rw [heq, norm_neg, sub_self]
    positivity
