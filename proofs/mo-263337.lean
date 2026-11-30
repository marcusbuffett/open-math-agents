import OMAStatements.S_mo_263337
import Mathlib

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _
  let e := T.quotKerEquivRange
  let n := NormedAddCommGroup.induced _ _ e e.injective
  letI : NormedAddCommGroup (H ⧸ LinearMap.ker T) := n
  letI : Module ℂ (H ⧸ LinearMap.ker T) :=
    Module.compHom _ (algebraMap ℂ C(X, ℂ))
  let m := (inferInstance : NormedAddCommGroup (LinearMap.range T))
  have hiso := @Isometry.of_dist_eq _ _ n.toPseudoMetricSpace m.toPseudoMetricSpace e
    (fun _ _ => rfl)
  let eIso : @IsometryEquiv _ _ n.toPseudoMetricSpace.toPseudoEMetricSpace
      m.toPseudoMetricSpace.toPseudoEMetricSpace := ⟨e.toEquiv, hiso⟩
  have hcomp := (@IsometryEquiv.completeSpace_iff _ _
    n.toPseudoMetricSpace.toPseudoEMetricSpace m.toPseudoMetricSpace.toPseudoEMetricSpace
    eIso).mpr (by assumption)
  let innerStructure : CStarModule C(X, ℂ) (H ⧸ LinearMap.ker T) := {
    inner := fun x y => ⟪e x, e y⟫_C(X, ℂ)
    inner_add_right := by simp
    inner_self_nonneg := CStarModule.inner_self_nonneg
    inner_self := CStarModule.inner_self.trans e.map_eq_zero_iff
    inner_op_smul_right := by simp
    inner_smul_right_complex := by
      intro z x y
      change ⟪e x, e ((algebraMap ℂ C(X, ℂ) z) • y)⟫_C(X, ℂ) = _
      rw [map_smul, algebraMap_smul, CStarModule.inner_smul_right_complex]
    star_inner := by simp
    norm_eq_sqrt_norm_inner_self := fun x => CStarModule.norm_eq_sqrt_norm_inner_self (e x)
  }
  exact ⟨e, n, innerStructure, T.quotKerEquivRange_apply_mk, fun _ _ => rfl,
    hiso, hcomp⟩
