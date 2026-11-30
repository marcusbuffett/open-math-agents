import OMAStatements.S_mo_337443

open OMA.S_mo_337443
open scoped BigOperators

private abbrev Coeff := PowerSeries ℚ

private noncomputable def toFin :
    MvPowerSeries Unit Coeff ≃+* MvPowerSeries (Fin 1) Coeff := by
  letI : Algebra Coeff (MvPowerSeries Unit Coeff) := MvPowerSeries.instAlgebra
  let e := MvPowerSeries.renameEquiv Coeff (Equiv.ofUnique Unit (Fin 1))
  exact e.toRingEquiv

private noncomputable def toIterated :
    MvPowerSeries (Option Unit) ℚ ≃+* MvPowerSeries (Fin 1) Coeff :=
  (MvPowerSeries.optionEquivLeft Unit ℚ).toRingEquiv.trans
    toFin

private noncomputable def swapVariables :
    MvPowerSeries (Fin 1) Coeff ≃+* MvPowerSeries (Fin 1) Coeff :=
  toIterated.symm.trans
    ((MvPowerSeries.renameEquiv ℚ (Equiv.swap none (some ()))).toRingEquiv.trans toIterated)

private theorem toIterated_none :
    toIterated (MvPowerSeries.X none) = MvPowerSeries.X 0 := by
  change MvPowerSeries.rename (Equiv.ofUnique Unit (Fin 1)) (MvPowerSeries.optionEquivLeft Unit ℚ (MvPowerSeries.X none)) = _
  rw [MvPowerSeries.optionEquivLeft_X_none]
  exact MvPowerSeries.rename_X (Equiv.ofUnique Unit (Fin 1)) ()

private theorem toIterated_some :
    toIterated (MvPowerSeries.X (some ())) = MvPowerSeries.C PowerSeries.X := by
  change MvPowerSeries.rename (Equiv.ofUnique Unit (Fin 1)) (MvPowerSeries.optionEquivLeft Unit ℚ (MvPowerSeries.X (some ()))) = _
  rw [MvPowerSeries.optionEquivLeft_X_some]
  exact MvPowerSeries.rename_C (Equiv.ofUnique Unit (Fin 1)) _

private theorem swap_constant :
    swapVariables (MvPowerSeries.C (PowerSeries.X : Coeff)) = MvPowerSeries.X 0 := by
  rw [← toIterated_some]
  change toIterated (MvPowerSeries.rename (Equiv.swap none (some ()))
    (toIterated.symm (toIterated (MvPowerSeries.X (some ()))))) = _
  rw [RingEquiv.symm_apply_apply, MvPowerSeries.rename_X, Equiv.swap_apply_right, toIterated_none]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337443.main) := by
  intro h
  let : IsAdicComplete (IsLocalRing.maximalIdeal Coeff) Coeff := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨e, he⟩ := h Coeff 1 1 swapVariables.toRingHom swapVariables.surjective
  have himage := he 0
  change swapVariables (e (MvPowerSeries.X 0)) = MvPowerSeries.X 0 at himage
  have hfixed : e (MvPowerSeries.C (PowerSeries.X : Coeff)) =
      MvPowerSeries.C (PowerSeries.X : Coeff) := e.commutes _
  have heq : (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Coeff) =
      MvPowerSeries.C PowerSeries.X := by
    apply e.injective
    rw [hfixed]
    exact swapVariables.injective (himage.trans swap_constant.symm)
  have hzero : (PowerSeries.X : Coeff) = 0 := by
    simpa using congrArg MvPowerSeries.constantCoeff heq.symm
  exact PowerSeries.X_ne_zero hzero
