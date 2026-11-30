import Mathlib

/-!
# Are the integer points of a simple linear algebraic group 2-generated?

Source: https://mathoverflow.net/questions/452315
Credit: @marcusbuffett

Take the number field to be ℚ and the linear algebraic group to be
the special orthogonal group of the positive definite form with diagonal
1, 2, 3, 4, 5. This is a form of SO₅, the simple group of type B₂;
its real points are conjugate to the compact group SO(5). Its integer
points are expressed below by the matrix equations for this form.
-/

namespace OMA.S_mo_452315

open Matrix

def form : Matrix (Fin 5) (Fin 5) ℤ :=
  diagonal fun i => (i.val : ℤ) + 1

private abbrev matrixOfSL (A : SpecialLinearGroup (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ := A

def points : Subgroup (SpecialLinearGroup (Fin 5) ℤ) where
  carrier := {A | (matrixOfSL A)ᵀ * form * matrixOfSL A = form}
  one_mem' := by
    change (1 : Matrix (Fin 5) (Fin 5) ℤ)ᵀ * form * 1 = form
    rw [transpose_one, one_mul, mul_one]
  mul_mem' {A B} hA hB := by
    change (matrixOfSL A)ᵀ * form * matrixOfSL A = form at hA
    change (matrixOfSL B)ᵀ * form * matrixOfSL B = form at hB
    change (matrixOfSL A * matrixOfSL B)ᵀ * form * (matrixOfSL A * matrixOfSL B) = form
    rw [transpose_mul]
    rw [show (matrixOfSL B)ᵀ * (matrixOfSL A)ᵀ * form * (matrixOfSL A * matrixOfSL B) =
      (matrixOfSL B)ᵀ * ((matrixOfSL A)ᵀ * form * matrixOfSL A) * matrixOfSL B by noncomm_ring, hA, hB]
  inv_mem' {A} hA := by
    change (matrixOfSL A)ᵀ * form * matrixOfSL A = form at hA
    change (matrixOfSL A⁻¹)ᵀ * form * matrixOfSL A⁻¹ = form
    conv_lhs => rw [← hA]
    have h : matrixOfSL A * matrixOfSL A⁻¹ = 1 := by
      exact congrArg (fun x : SpecialLinearGroup (Fin 5) ℤ => matrixOfSL x) (mul_inv_cancel A)
    rw [show (matrixOfSL A⁻¹)ᵀ * ((matrixOfSL A)ᵀ * form * matrixOfSL A) * matrixOfSL A⁻¹ =
      (matrixOfSL A * matrixOfSL A⁻¹)ᵀ * form * (matrixOfSL A * matrixOfSL A⁻¹) by
        rw [transpose_mul]; noncomm_ring, h, transpose_one, one_mul, mul_one]

theorem main : ¬ ∃ A B : points, Subgroup.closure ({A, B} : Set points) = ⊤ := by
  sorry

end OMA.S_mo_452315
