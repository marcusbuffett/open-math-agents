import OMAStatements.S_mo_351544

open OMA.S_mo_351544
open scoped BigOperators

open CategoryTheory
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_351544.main := by
  intro C _ _ D _ _ _ res _ P X hp
  let Y := res.obj X
  let adj := tensorRightAdjunction Y (Yᘁ)
  haveI := (tensorRightAdjunction (Yᘁ) ((Yᘁ)ᘁ)).isLeftAdjoint
  exact (adj.map_projective _ hp).of_iso (Functor.Monoidal.μIso res P X)
