import OMAStatements.S_mo_373157
import Mathlib

open OMA.S_mo_373157

open scoped BigOperators MonoidAlgebra

private theorem coeff_rowSum {n : ℕ} (R : Subgroup (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) [Decidable (g ∈ R)] :
    (rowSum R).coeff g = if g ∈ R then 1 else 0 := by
  classical
  rw [rowSum]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  intro n R C g
  classical
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    rw [rowSum]
  rw [columnSum]
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single_mul_apply,
    coeff_rowSum]
  rw [signedCount]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.mul_sum]
  congr 1
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, rowCount,
    Finset.filter_filter]
