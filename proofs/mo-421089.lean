import OMAStatements.S_mo_421089

open OMA.S_mo_421089

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_421089.main := by
  intro C _ _ c hc
  constructor
  · intro X Y f _
    have hpb := Subobject.isPullback f (⊥ : Subobject Y)
    have hz : ((Subobject.pullback f).obj ⊥).arrow = 0 := by
      apply (cancel_mono f).mp
      rw [zero_comp, ← hpb.w, Subobject.bot_arrow, comp_zero]
    have hbot : (Subobject.pullback f).obj ⊥ = ⊥ := by
      simpa only [Subobject.mk_arrow] using (Subobject.mk_eq_bot_iff_zero.mpr hz)
    simpa only [hbot] using hc f (⊥ : Subobject Y)
  · intro X P
    let Q := cokernel P.arrow
    let q := cokernel.π P.arrow
    have hpb := Subobject.isPullback q (⊥ : Subobject Q)
    have hzero : ((Subobject.pullback q).obj ⊥).arrow ≫ q = 0 := by
      rw [← hpb.w, Subobject.bot_arrow, comp_zero]
    have hp : (Subobject.pullback q).obj ⊥ = P := by
      apply le_antisymm
      · exact Subobject.le_of_comm (Abelian.monoLift P.arrow _ hzero) (Abelian.monoLift_comp ..)
      · have h : (0 : (P : C) ⟶ (↑(⊥ : Subobject Q) : C)) ≫
            (⊥ : Subobject Q).arrow = P.arrow ≫ q := by simp [q]
        exact Subobject.le_of_comm (hpb.lift 0 P.arrow h) (hpb.lift_snd 0 P.arrow h)
    have hformula := hc q (⊥ : Subobject Q)
    rw [hp] at hformula
    refine ⟨hformula, ?_⟩
    rw [hformula]
    constructor
    · intro h
      let T := c Q ⊥
      have hs := Subobject.isPullback q T
      have hepi : Epi ((Subobject.pullback q).obj T).arrow := by
        change (Subobject.pullback q).obj T = ⊤ at h
        rw [h]
        infer_instance
      have : Epi (((Subobject.pullback q).obj T).arrow ≫ q) := by dsimp [q]; infer_instance
      have : Epi T.arrow := epi_of_epi_fac hs.w
      exact (Subobject.isIso_arrow_iff_eq_top T).mp (isIso_of_mono_of_epi _)
    · intro h
      rw [h, Subobject.pullback_top]
