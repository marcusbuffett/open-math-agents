import OMAStatements.S_mo_292173
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  classical
  intro F G X _ _ _ _ _ V _ _ _ g stalk T hT
  let b := fun x : X => Module.finBasis F (V x)
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : g⁻¹ • x = x
  · rw [dif_pos h, LinearMap.trace_eq_matrix_trace F (b x), Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, hT,
      LinearMap.comp_apply]
    have hsingle (y : X) (hy : y = x) :
        Pi.single x (b x i) y =
          (cast (congrArg (fun z => V x →ₗ[F] V z) hy.symm)
            (LinearMap.id : V x →ₗ[F] V x)) (b x i) := by
      subst y
      simp
    rw [hsingle _ h]
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, hT, Pi.single_eq_of_ne h]
