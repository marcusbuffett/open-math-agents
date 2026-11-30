import OMAStatements.S_mo_309273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  refine ⟨⟨IsAlgClosed.lift⟩, ?_, Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω⟩
  intro f g
  let liftToClosure (φ : AlgebraicClosure F →ₐ[ℚ] Ω) :
      AlgebraicClosure F →ₐ[ℚ] algebraicClosure ℚ Ω :=
    φ.codRestrict (algebraicClosure ℚ Ω).toSubalgebra fun x =>
      (map_mem_algebraicClosure_iff φ).2 (mem_algebraicClosure_iff.2
        (Algebra.IsAlgebraic.isAlgebraic x))
  have bij (φ : AlgebraicClosure F →ₐ[ℚ] Ω) : Function.Bijective (liftToClosure φ) := by
    have hcomp : (liftToClosure φ).toRingHom.comp (algebraMap ℚ (AlgebraicClosure F)) =
        algebraMap ℚ (algebraicClosure ℚ Ω) :=
      RingHom.ext (liftToClosure φ).commutes
    have hintegral : ((liftToClosure φ).toRingHom.comp
        (algebraMap ℚ (AlgebraicClosure F))).IsIntegral := by
      rw [hcomp]
      exact fun x => (isIntegral_algHom_iff (algebraicClosure ℚ Ω).val Subtype.val_injective).1
        (mem_algebraicClosure_iff'.1 x.property)
    exact IsAlgClosed.ringHom_bijective_of_isIntegral _ hintegral.tower_top
  let f' := AlgEquiv.ofBijective (liftToClosure f) (bij f)
  let g' := AlgEquiv.ofBijective (liftToClosure g) (bij g)
  refine ⟨g'.trans f'.symm, ?_, ?_⟩
  · ext x
    exact congrArg Subtype.val (f'.apply_symm_apply (g' x))
  · intro σ hσ
    ext x
    apply f.injective
    exact DFunLike.congr_fun (hσ.trans (show g = f.comp
      (g'.trans f'.symm).toAlgHom by
        ext y
        exact (congrArg Subtype.val (f'.apply_symm_apply (g' y))).symm)) x
