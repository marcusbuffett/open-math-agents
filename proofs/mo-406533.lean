import OMAStatements.S_mo_406533
import Mathlib

open OMA.S_mo_406533 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z L P D
  have row : z • 1 - (L + D) = P.updateRow a (P a + (-s) • Pi.single a 1) := by
    rw [← sub_sub]
    ext i j
    change (P - D) i j = _
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [D, Matrix.single, sub_eq_add_neg]
      · simp [D, Matrix.single, hj, Ne.symm hj]
    · simp [D, Matrix.single, hi, Ne.symm hi]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, row, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, ← Matrix.adjugate_apply, sub_eq_add_neg, neg_mul]
