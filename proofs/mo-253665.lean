import OMAStatements.S_mo_253665

open OMA.S_mo_253665

theorem OMA.solution : type_of% @OMA.S_mo_253665.main := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, id, 0,
    contDiff_const, contDiff_const, contDiff_const, contDiff_id, rfl, rfl, ?_⟩
  norm_num [tangentBracket, deriv_id]
