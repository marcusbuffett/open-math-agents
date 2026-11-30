import OMAStatements.S_mo_381579

open OMA.S_mo_381579
open scoped BigOperators

open Matrix InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_381579.main := by
  intro n A σ
  let e := EuclideanSpace.basisFun (ι := Fin n) ℝ
  let B := A * σ.permMatrix ℝ
  let f (i : Fin n) := Matrix.toLin e.toBasis e.toBasis B (e i)
  have hsize := Module.finrank_eq_card_basis e.toBasis
  let b := gramSchmidtOrthonormalBasis hsize f
  refine ⟨e.toBasis.toMatrix b, b.toBasis.toMatrix f, ?_, ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact gramSchmidtOrthonormalBasis_inv_isUpperTriangular hsize f
  · change B = e.toBasis.toMatrix b.toBasis * b.toBasis.toMatrix f
    rw [Module.Basis.toMatrix_mul_toMatrix]
    change B = e.toBasis.toMatrix f
    rw [← LinearMap.toMatrix_toLin e.toBasis e.toBasis B, LinearMap.toMatrix_eq_basisToMatrix]
    rfl
