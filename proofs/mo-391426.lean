import OMAStatements.S_mo_391426

open OMA.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  constructor
  · intro S
    simp only [enumerate, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
    constructor
    · rintro ⟨hsub, hc, hfst, hsnd⟩
      exact ⟨hsub, hc, Finset.card_image_iff.mp (hfst.trans hc.symm),
        Finset.card_image_iff.mp (hsnd.trans hc.symm)⟩
    · rintro ⟨hsub, hc, hfst, hsnd⟩
      exact ⟨hsub, hc, (Finset.card_image_iff.mpr hfst).trans hc,
        (Finset.card_image_iff.mpr hsnd).trans hc⟩
  · refine ⟨Finset.card_powersetCard _ _, ?_⟩
    have hE : E.card ≤ n ^ 2 := by
      calc
        E.card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
        _ = n ^ 2 := by simp [Fintype.card_prod, pow_two]
    rw [Finset.card_powersetCard, pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hE _)
