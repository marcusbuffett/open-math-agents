import OMAStatements.S_mo_182256

open OMA.S_mo_182256
open scoped BigOperators

open Matrix Set

private theorem row_transform {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (M * N).row i = N.vecMulLinear (M.row i) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have hprod (A B : Matrix (Fin d) (Fin d) ℝ) :
      rowSimplex (A * B) = B.vecMulLinear '' rowSimplex A := by
    unfold rowSimplex
    rw [B.vecMulLinear.image_convexHull, Set.image_insert_eq, map_zero]
    congr 1
    ext x
    simp only [mem_insert_iff, mem_range, mem_image]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨A.row i, ⟨i, rfl⟩, rfl⟩
    · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  refine ⟨hprod M N, ?_, ?_⟩
  · intro u v
    rw [vecMulLinear_apply, vecMulLinear_apply, dotProduct_vecMul_transpose,
      dotProduct_comm]
  · intro h
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr h
    refine ⟨?_, fun i => ?_⟩
    · rw [← hprod, M.mul_nonsing_inv hunit]
    · rw [← row_transform, M.nonsing_inv_mul hunit]
