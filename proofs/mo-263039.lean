import OMAStatements.S_mo_263039

open OMA.S_mo_263039
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have hz : ∑ i, r i • T i = 0 := by
      ext x
      simpa [LinearMap.sum_apply] using hT x
    obtain ⟨k, a, U, hU, ha⟩ := h hz
    refine ⟨k, a, U, ha, fun i x => ?_⟩
    simpa [LinearMap.sum_apply] using DFunLike.congr_fun (hU i) x
  · intro h n r T hT
    have hz (x : _) : ∑ i, r i • T i x = 0 := by
      simpa [LinearMap.sum_apply] using DFunLike.congr_fun hT x
    obtain ⟨k, a, U, ha, hU⟩ := h n r T hz
    refine ⟨k, a, U, fun i => ?_, ha⟩
    ext x
    simpa [LinearMap.sum_apply] using hU i x
