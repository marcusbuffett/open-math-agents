import OMAStatements.S_mo_508534

open OMA.S_mo_508534
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

private theorem baerSum_eq_add {R : Type*} [Ring R]
    {M N : ModuleCat Rᵐᵒᵖ} (x y : Ext M N 1) : baerSum x y = x + y := by
  simp [baerSum, extDirectSum, Ext.biprodAddEquiv_symm_apply,
    Ext.comp_add, Ext.add_comp, Ext.comp_assoc_of_second_deg_zero]

theorem OMA.solution : type_of% @OMA.S_mo_508534.main := by
  intros
  simp only [baerSum_eq_add, add_assoc]
