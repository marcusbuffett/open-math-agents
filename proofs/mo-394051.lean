import OMAStatements.S_mo_394051

open OMA.S_mo_394051
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits MonoidalClosed

theorem OMA.solution : type_of% @OMA.S_mo_394051.main := by
  intro J _ D c hc
  let _ : PreservesLimitsOfShape Jᵒᵖ presheaves := by
    unfold presheaves
    let _ : Cat.opFunctor.IsEquivalence := Cat.opEquivalence.isEquivalence_functor
    infer_instance
  exact ⟨isLimitOfPreserves presheaves hc.op⟩
