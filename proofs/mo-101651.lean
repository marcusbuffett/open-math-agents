import OMAStatements.S_mo_101651
import Mathlib

open Matrix OMA.S_mo_101651

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i
  let A := delete n M i
  let c : {j : Fin n // j ≠ i} → ℝ := fun j => b j.val
  change A.det ≠ 0 →
    ((∃ x, A *ᵥ x = c ∧ ∀ j, 0 ≤ x j) ↔
      ∀ j, 0 ≤ A.det * (A.updateCol j c).det)
  intro hA
  constructor
  · rintro ⟨x, hx, hx₀⟩ j
    have hC : A.cramer c = A.det • x := by
      rw [cramer_eq_adjugate_mulVec, ← hx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hj := congrFun hC j
    rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, ← mul_assoc, ← pow_two]
    exact mul_nonneg (sq_nonneg _) (hx₀ j)
  · intro hs
    let x := A.det⁻¹ • A.cramer c
    refine ⟨x, ?_, ?_⟩
    · change A *ᵥ (A.det⁻¹ • A.cramer c) = c
      rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · intro j
      have hp : x j = (A.det * (A.updateCol j c).det) / A.det ^ 2 := by
        simp [x, cramer_apply, smul_eq_mul]
        field_simp
      rw [hp]
      exact div_nonneg (hs j) (sq_nonneg _)
