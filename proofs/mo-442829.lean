import OMAStatements.S_mo_442829

open OMA.S_mo_442829
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

theorem OMA.solution : type_of% @OMA.S_mo_442829.main := by
  intro m p k f _ hMilnor
  let R := ZMod 2
  let X := TopCat.of (zeroSet m p f)
  let I := ZerothHomotopy X
  let e := TopCat.singularHomology₀Iso X (ModuleCat.of R R) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit R R I)
  have hzero : betti X 0 = Cardinal.mk I := by
    change Module.rank R _ = _
    exact e.toLinearEquiv.rank_eq.trans (rank_finsupp_self' (R := R))
  calc
    _ ≤ Cardinal.mk I :=
      Cardinal.mk_le_of_surjective ZerothHomotopy.toConnectedComponents_surjective
    _ = betti X 0 := hzero.symm
    _ ≤ Cardinal.sum (betti X) := Cardinal.le_sum _ 0
    _ ≤ _ := hMilnor
