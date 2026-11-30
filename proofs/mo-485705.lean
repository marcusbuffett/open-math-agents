import OMAStatements.S_mo_485705

open Set OMA.S_mo_485705

private theorem openNucleus_le_iff {L : Type*} [Order.Frame L] (j : Nucleus L) (c : L) :
    openNucleus c ≤ j ↔ j c = ⊤ := by
  constructor
  · intro h
    exact top_unique (by simpa [openNucleus] using h c)
  · intro h a
    calc
      c ⇨ a ≤ j (c ⇨ a) := j.le_apply
      _ = j (c ⇨ a) ⊓ j c := by rw [h, inf_top_eq]
      _ = j ((c ⇨ a) ⊓ c) := (j.map_inf).symm
      _ ≤ j a := j.monotone himp_inf_le

private theorem fixed_prenucleus {L : Type*} [Order.Frame L] (F : Set L)
    (ht : ⊤ ∈ F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  have ha : a ≤ prenucleus F a := le_sSup ⟨⊤, ht, inf_le_left⟩
  constructor
  · intro h c hc
    have hle : c ⇨ a ≤ prenucleus F a := le_sSup ⟨c, hc, himp_inf_le⟩
    exact le_antisymm (hle.trans_eq h) le_himp
  · intro h
    apply le_antisymm _ ha
    apply sSup_le
    rintro b ⟨c, hc, hbc⟩
    rw [← h c hc]
    exact le_himp_iff.mpr hbc

private def commonFixed {L : Type*} [Order.Frame L] (F : Set L) : Sublocale L where
  carrier := {a | ∀ c ∈ F, c ⇨ a = a}
  sInf_mem' S hS := by
    intro c hc
    refine le_antisymm (le_sInf fun x hx => ?_) le_himp
    exact (himp_le_himp_left (sInf_le hx)).trans_eq ((hS hx) c hc)
  himp_mem' a b hb := by
    intro c hc
    exact (himp_left_comm c a b).trans (congrArg (a ⇨ ·) (hb c hc))

private theorem commonFixed_nucleus {L : Type*} [Order.Frame L] (F : Set L) :
    (commonFixed F).toNucleus = ⨆ c : F, openNucleus c.val := by
  apply le_antisymm
  · apply Nucleus.range_subset_range.mp
    rw [Sublocale.range_toNucleus]
    intro a ha c hc
    have hle : openNucleus c ≤ ⨆ c : F, openNucleus c.val :=
      le_iSup (fun c : F => openNucleus c.val) ⟨c, hc⟩
    exact le_antisymm ((hle a).trans_eq (Nucleus.mem_range.mp ha)) le_himp
  · apply iSup_le
    intro c
    apply Nucleus.range_subset_range.mp
    rw [Sublocale.range_toNucleus]
    intro a ha
    exact Nucleus.mem_range.mpr (ha c c.property)

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  constructor
  · constructor
    · rintro ⟨F, hF, h⟩
      have hJ : j = (commonFixed F).toNucleus := by
        apply le_antisymm <;> apply Nucleus.range_subset_range.mp
        · rw [Sublocale.range_toNucleus]
          intro a ha
          exact Nucleus.mem_range.mpr ((h a).mpr ((fixed_prenucleus F hF.1 a).mpr ha))
        · rw [Sublocale.range_toNucleus]
          intro a ha
          exact (fixed_prenucleus F hF.1 a).mp ((h a).mp (Nucleus.mem_range.mp ha))
      have hjF : ∀ c ∈ F, j c = ⊤ := by
        intro c hc
        apply (openNucleus_le_iff j c).mp
        rw [hJ, commonFixed_nucleus]
        exact le_iSup (fun c : F => openNucleus c.val) ⟨c, hc⟩
      apply le_antisymm
      · calc
          j = (commonFixed F).toNucleus := hJ
          _ = ⨆ c : F, openNucleus c.val := commonFixed_nucleus F
          _ ≤ _ := iSup_le fun c => le_iSup
            (fun c : {c : L // j c = ⊤} => openNucleus c.val) ⟨c, hjF c c.property⟩
      · exact iSup_le fun c => (openNucleus_le_iff j c).mpr c.property
    · intro h
      let F : Set L := {c | j c = ⊤}
      have hF : frameFilter F := by
        refine ⟨map_top j, ?_, ?_⟩
        · intro a b ha hab
          exact top_unique ((show j a = ⊤ from ha) ▸ j.monotone hab)
        · intro a b ha hb
          change j (a ⊓ b) = ⊤
          rw [j.map_inf, show j a = ⊤ from ha, show j b = ⊤ from hb, inf_top_eq]
      refine ⟨F, hF, fun a => ?_⟩
      rw [fixed_prenucleus F hF.1]
      have hj : j = (commonFixed F).toNucleus := h.trans (commonFixed_nucleus F).symm
      change j a = a ↔ a ∈ commonFixed F
      rw [← Nucleus.mem_range, hj, Sublocale.range_toNucleus]
      rfl
  · intro F hF h
    exact (h ⊥).trans (fixed_prenucleus F hF.1 ⊥)
