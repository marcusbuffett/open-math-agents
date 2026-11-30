import OMAStatements.S_mo_334576
import Mathlib

open OMA.S_mo_334576
open scoped RealInnerProductSpace

private theorem error_decomposition (P : Finset E) (hP : P.Nonempty) (u : E) (r : ℝ) :
    squaredError P u r =
      (∑ p ∈ P, ‖p - center P‖ ^ 2) - inertia P u +
      (P.card : ℝ) * (⟪center P, u⟫ - r) ^ 2 := by
  let t : ℝ := ⟪center P, u⟫ - r
  have hc : (P.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr hP)
  have hcenter : (P.card : ℝ) * ⟪center P, u⟫ = ∑ p ∈ P, ⟪p, u⟫ := by
    rw [center, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, sum_inner]
  have hcross : ∑ p ∈ P, ⟪p - center P, u⟫ = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcenter, sub_self]
  have hexpand (p : E) :
      (⟪p, u⟫ - r) ^ 2 = ⟪p - center P, u⟫ ^ 2 +
          2 * t * ⟪p - center P, u⟫ + t ^ 2 := by
    rw [inner_sub_left]
    dsimp [t]
    ring
  calc
    squaredError P u r =
        ∑ p ∈ P, (⟪p - center P, u⟫ ^ 2 + 2 * t * ⟪p - center P, u⟫ + t ^ 2) :=
      Finset.sum_congr rfl fun p _ ↦ hexpand p
    _ = _ := by
      simp only [inertia, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hcross, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, t]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_334576.main := by
  intro P hP u r hu
  have hc : 0 < (P.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hP)
  constructor
  · intro h
    have he := h u hu ⟪center P, u⟫
    rw [error_decomposition P hP u r, error_decomposition P hP u ⟪center P, u⟫] at he
    simp [sub_self] at he
    have hmul : (P.card : ℝ) * (⟪center P, u⟫ - r) ^ 2 ≤ 0 := by linarith only [he]
    have hsq := nonpos_of_mul_nonpos_right hmul hc
    have hr : r = ⟪center P, u⟫ := by nlinarith
    refine ⟨hr, ?_⟩
    intro v hv
    have hh := h v hv ⟪center P, v⟫
    rw [hr, error_decomposition P hP u ⟪center P, u⟫,
      error_decomposition P hP v ⟪center P, v⟫] at hh
    simp [sub_self] at hh
    linarith
  · rintro ⟨rfl, h⟩ v hv s
    rw [error_decomposition P hP u, error_decomposition P hP v]
    have hh := h v hv
    have hn : 0 ≤ (P.card : ℝ) * (⟪center P, v⟫ - s) ^ 2 := by positivity
    simp [sub_self]
    linarith
