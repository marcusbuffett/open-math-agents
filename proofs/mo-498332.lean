import OMAStatements.S_mo_498332
import Mathlib

open OMA.S_mo_498332

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC _ L
  refine ⟨isLeftAdjoint_iff_hasTerminal_costructuredArrow, ?_⟩
  intro R S hR hS Y
  exact hC ⟨(hR.rightAdjointUniq hS).app Y⟩
