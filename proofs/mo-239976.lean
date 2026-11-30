import OMAStatements.S_mo_239976
import Mathlib

open Polynomial OMA.S_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (by
      rintro _ ⟨i, rfl⟩
      have hp := hx i
      exact (isAlgebraic_iff_isIntegral.mp ⟨p i, hp.1.ne_zero, hp.2.2.2.1⟩))
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ E
  let y : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  let C : Matrix (Fin n) (Fin pb.dim) ℚ := fun i j => pb.basis.repr (y i) j
  have hgen : IsIntegral ℚ pb.gen := pb.isIntegral_gen
  have hval : Function.Injective (E.val : E →ₐ[ℚ] ℝ) := E.val.injective
  refine ⟨E.val pb.gen, pb.dim, C, hgen.map E.val, ?_, ?_, ?_⟩
  · rw [minpoly.algHom_eq E.val hval]
    exact pb.natDegree_minpoly
  · intro i
    have h := congrArg E.val (pb.basis.sum_repr (y i))
    simpa [C, y, pb.basis_eq_pow, Algebra.smul_def] using h.symm
  · have hl : LinearIndependent ℚ x ↔ LinearIndependent ℚ y := by
      simpa [Function.comp_def, y] using
        (LinearMap.linearIndependent_iff (v := y) E.val.toLinearMap (LinearMap.ker_eq_bot.mpr hval))
    let coe : (Fin pb.dim →₀ ℚ) →ₗ[ℚ] (Fin pb.dim → ℚ) := Finsupp.lcoeFun
    have hinj : Function.Injective coe := by
      intro a b h
      exact Finsupp.ext (congrFun h)
    have hl' : LinearIndependent ℚ y ↔ LinearIndependent ℚ C.row := by
      exact (LinearMap.linearIndependent_iff (coe.comp pb.basis.repr.toLinearMap)
        (LinearMap.ker_eq_bot.mpr (hinj.comp pb.basis.repr.injective))).symm
    rw [hl, hl', Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span]
    simp [Set.finrank, eq_comm]
