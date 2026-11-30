import OMAStatements.S_mo_487411

open OMA.S_mo_487411
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  let i : E →* T :=
    { toFun := fun e => e • (1 : T)
      map_one' := one_smul _ _
      map_mul' := fun e f => by simpa only [mul_one] using (h e f 1 1).symm }
  refine ⟨i, fun _ => rfl, ?_⟩
  rintro _ ⟨e, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro t
  change t * (e • (1 : T)) = (e • (1 : T)) * t
  calc
    _ = e • t := by simpa only [one_smul, one_mul, mul_one] using h 1 e t 1
    _ = _ := by simpa only [one_smul, one_mul, mul_one] using (h e 1 1 t).symm
