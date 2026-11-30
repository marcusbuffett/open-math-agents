import OMAStatements.S_mo_62719

open OMA.S_mo_62719
open scoped BigOperators

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ _ c
  have hgt : gᵀ = g := by
    simpa using hg.1.eq
  let C := c • J
  have hCt : Cᵀ = -C := by simp [C, hJ]
  have hform : g + c • (g * J - J * g) =
      (1 + C)ᵀ * g * (1 + C) - Cᵀ * g * C := by
    simp only [transpose_add, transpose_one, hCt]
    have hcomm : c • (g * J - J * g) = g * C - C * g := by
      simp [C, smul_sub]
    rw [hcomm]
    noncomm_ring
  have hsym : (g + c • (g * J - J * g)).IsHermitian := by
    change (g + c • (g * J - J * g))ᴴ = _
    simp [conjTranspose_eq_transpose_of_trivial, transpose_mul, hgt, hJ, sub_eq_add_neg, add_comm]
  rw [posDef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, star_trivial]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  change _ ↔ (C *ᵥ v) ⬝ᵥ (g *ᵥ (C *ᵥ v)) <
    ((1 + C) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + C) *ᵥ v))
  rw [hform, sub_mulVec, dotProduct_sub]
  simp only [← mulVec_mulVec, dotProduct_transpose_mulVec, sub_pos]
  rw [dotProduct_comm (g *ᵥ (C *ᵥ v)), dotProduct_comm (g *ᵥ ((1 + C) *ᵥ v))]
