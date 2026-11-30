import OMAStatements.S_mo_35005

open OMA.S_mo_35005

private theorem exact_result (n : ℕ) :
    Y (n + 1) / 2 - Y n = (1 / 2 : ℚ) ^ (n + 2) := by
  induction n with
  | zero => norm_num [Y]
  | succ n ih =>
    rw [show Y (n + 1 + 1) = (5 / 2) * Y (n + 1) - Y n by rfl,
      show (1 / 2 : ℚ) ^ (n + 1 + 2) = (1 / 2) ^ (n + 2) * (1 / 2) by rw [← pow_succ]]
    linarith only [ih]

private theorem large_Y (n : ℕ) : (2 : ℚ) ^ n ≤ Y n := by
  induction n with
  | zero => norm_num [Y]
  | succ n ih =>
    have h := exact_result n
    rw [pow_succ]
    linarith only [ih, h, pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) (n + 2)]

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  have h0 (n : ℕ) : result n 0 = (1 / 2 : ℚ) ^ (n + 2) := by
    simpa [result] using exact_result n
  refine ⟨fun n => ?_, h0, fun n δ hδ => ?_⟩
  · simp only [pow_add, pow_one]
    ring
  · have hy : 0 ≤ Y (n + 1) := (pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _).trans (large_Y _)
    have hp : 0 < (1 / 2 : ℚ) ^ (n + 2) := by positivity
    have he : result n δ - result n 0 = δ * Y (n + 1) / 2 := by unfold result; ring
    rw [he, h0, abs_of_nonneg (show 0 ≤ δ * Y (n + 1) / 2 by positivity), abs_of_pos hp]
    apply (le_div_iff₀ hp).mpr
    have hf : (4 : ℚ) ^ (n + 1) * (1 / 2) ^ (n + 2) = 2 ^ (n + 1) / 2 := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (1 / 2 : ℚ), ← mul_assoc, ← mul_pow]
      norm_num [div_eq_mul_inv]
    rw [mul_assoc, hf]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (large_Y _) hδ) (by norm_num)
