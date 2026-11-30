import OMAStatements.S_mo_256448
import Mathlib

open Order

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hdist⟩
    have hv : g (x \ y) = ⊥ := by rw [map_sdiff, sdiff_eq_bot_iff.mpr hg]
    refine ⟨?_, ?_⟩
    · intro ht
      rw [ht, map_top] at hv
      exact top_ne_bot hv
    · simpa [hv] using hdist (x \ y)
  · rintro ⟨hv, hbound⟩
    classical
    obtain ⟨I, hI, hmax⟩ :=
      (Ideal.isProper_principal_iff.mpr hv).exists_le_maximal
    let _ : I.IsMaximal := hmax
    have hmem : x \ y ∈ I := hI (Ideal.mem_principal.mpr le_rfl)
    let c := h (x \ y)
    let f (z : A) := h z \ c ⊔ if z ∈ I then ⊥ else c
    have hcap (z : A) : f z ⊓ c = if z ∈ I then ⊥ else c := by
      have hd : (h z \ c) ⊓ c = ⊥ := by
        rw [sdiff_eq, inf_assoc, compl_inf_self, inf_bot_eq]
      simp only [f, inf_sup_right, hd, bot_sup_eq]
      split <;> simp
    have hcut (z : A) : f z \ c = h z \ c := by
      simp only [f, sup_sdiff, sdiff_idem]
      split <;> simp
    have reconstruct (w : B) : w \ c ⊔ w ⊓ c = w := by
      rw [sdiff_eq, ← inf_sup_left, show cᶜ ⊔ c = ⊤ from by simp, inf_top_eq]
    have parts {u v : B} (h₁ : u \ c = v \ c) (h₂ : u ⊓ c = v ⊓ c) : u = v := by
      rw [← reconstruct u, ← reconstruct v, h₁, h₂]
    let g : BoundedLatticeHom A B :=
      { toFun := f
        map_bot' := by simp [f, I.bot_mem]
        map_top' := by simp [f, hmax.toIsProper.top_notMem]
        map_sup' := fun a d => by
          apply parts
          · rw [hcut, sup_sdiff, hcut, hcut, map_sup, sup_sdiff]
          · rw [hcap, inf_sup_right, hcap, hcap, Ideal.sup_mem_iff]
            by_cases ha : a ∈ I <;> by_cases hd : d ∈ I <;> simp [ha, hd]
        map_inf' := fun a d => by
          apply parts
          · rw [hcut, show (f a ⊓ f d) \ c = (f a \ c) ⊓ (f d \ c) by
              rw [sdiff_eq, inf_inf_distrib_right, ← sdiff_eq, ← sdiff_eq], hcut, hcut, map_inf]
            rw [sdiff_eq, inf_inf_distrib_right, ← sdiff_eq, ← sdiff_eq]
          · have hp : Order.Ideal.IsPrime I := inferInstance
            have hi : a ⊓ d ∈ I ↔ a ∈ I ∨ d ∈ I :=
              ⟨hp.mem_or_mem,
                fun hm => hm.elim (fun ha => I.lower inf_le_left ha)
                  (fun hd => I.lower inf_le_right hd)⟩
            rw [hcap, inf_inf_distrib_right, hcap, hcap, hi]
            by_cases ha : a ∈ I <;> by_cases hd : d ∈ I <;> simp [ha, hd] }
    refine ⟨g, ?_, fun z => (symmDiff_le ?_ ?_).trans hbound⟩
    · apply sdiff_eq_bot_iff.mp
      rw [← map_sdiff]
      change f (x \ y) = ⊥
      simp [f, c, hmem]
    · change h z ≤ f z ⊔ c
      exact le_sup_sdiff.trans (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    · change f z ≤ h z ⊔ c
      apply sup_le (sdiff_le.trans le_sup_left)
      split <;> simp [le_sup_right]
