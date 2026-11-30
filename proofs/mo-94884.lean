import OMAStatements.S_mo_94884

open OMA.S_mo_94884
open scoped BigOperators

open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨b, hb, _, hdiff, _, hbx⟩ := exists_contDiff_tsupport_subset (n := 1) hU
  refine ⟨fun w => f w + (b w : ℂ) * (z - f x), ?_, ?_, ?_⟩
  · exact hf.add ((Complex.ofRealCLM.contDiff.comp hdiff).mul contDiff_const)
  · intro w hw
    have hz : b w = 0 := by
      by_contra hn
      exact hb (subset_closure (show w ∈ Function.support b from hn)) hw
    simp [hz]
  · change f x + (b x : ℂ) * (z - f x) = z
    rw [hbx, Complex.ofReal_one, one_mul]
    abel
