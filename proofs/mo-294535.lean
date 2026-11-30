import OMAStatements.S_mo_294535

open OMA.S_mo_294535
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  let CJ := constantSheaf J (Type _)
  let CK := constantSheaf K (Type _)
  have terminalJ : IsTerminal (CJ.obj PUnit) := by
    unfold CJ constantSheaf
    exact Types.isTerminalPUnit.isTerminalObj _
  have terminalK : IsTerminal (CK.obj PUnit) := by
    unfold CK constantSheaf
    exact Types.isTerminalPUnit.isTerminalObj _
  let e := (terminalK.isTerminalObj F).uniqueUpToIso terminalJ
  let a := Adjunction.ofIsLeftAdjoint F
  let i := Sheaf.ΓNatIsoCoyoneda K PUnit
  let j := Sheaf.ΓNatIsoCoyoneda J PUnit
  let k := a.compCoyonedaIso.app (op (CK.obj PUnit))
  let h := Functor.isoWhiskerLeft _ i ≪≫ k.symm ≪≫ coyoneda.mapIso e.op.symm ≪≫ j.symm
  exact ⟨(((constantSheafΓAdj K _).comp a).ofNatIsoRight h).leftAdjointUniq
    (constantSheafΓAdj J _) |>.app X⟩
