import OMAStatements.S_mo_167476
import Mathlib

open MeasureTheory Filter OMA.S_mo_167476

theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro ν _ M a c ha hc hM
  let q (w x : ℝ) := (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w
  let b (w : ℝ) := c * Real.exp (11 * a * M ^ 2) * Real.exp (-(a / 4 * w ^ 2))
  have hn (w : ℝ) : Integrable (fun x ↦ noise a c (w - x)) ν := by
    apply (integrable_const c).mono'
    · exact (by unfold noise; fun_prop : Continuous (fun x ↦ noise a c (w - x))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      unfold noise
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (show -(a * (w - x) ^ 2) ≤ 0 from neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _)))) hc.le
  have hM2 : ∀ᵐ x ∂ν, x ^ 2 ≤ M ^ 2 := by
    filter_upwards [hM] with x hx
    nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ M + |x| by linarith [abs_nonneg x])]
  let lo (w : ℝ) := c * Real.exp (-(a * (5 / 4 * w ^ 2 + 5 * M ^ 2)))
  have hlo (w : ℝ) : lo w ≤ marginal ν a c w := by
    calc
      lo w = ∫ _ : ℝ, lo w ∂ν := by simp
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) (hn w)
        filter_upwards [hM2] with x hx
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc.le
        have hh : (w - x) ^ 2 ≤ 5 / 4 * w ^ 2 + 5 * M ^ 2 := by
          nlinarith [sq_nonneg (w / 2 + 2 * x)]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hh ha.le)
  have hpos (w : ℝ) : 0 < marginal ν a c w :=
    (mul_pos hc (Real.exp_pos _)).trans_le (hlo w)
  have hmarg : Measurable (marginal ν a c) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (by unfold Function.uncurry noise; fun_prop : Continuous
      (Function.uncurry fun w x : ℝ ↦ noise a c (w - x))).stronglyMeasurable
  have hq : StronglyMeasurable (Function.uncurry q) := by
    have hn' : Measurable (fun p : ℝ × ℝ ↦ noise a c (p.1 - p.2)) :=
      (by unfold noise; fun_prop : Continuous (fun p : ℝ × ℝ ↦ noise a c (p.1 - p.2))).measurable
    exact (((hn'.div (hmarg.comp measurable_fst)).pow_const 2).mul
      (hmarg.comp measurable_fst)).stronglyMeasurable
  have hbound (w : ℝ) : ∀ᵐ x ∂ν, ‖q w x‖ ≤ b w := by
    filter_upwards [hM2] with x hx
    have hh : 3 / 4 * w ^ 2 - 3 * M ^ 2 ≤ (w - x) ^ 2 := by
      nlinarith [sq_nonneg (w / 2 - 2 * x)]
    have hhi : noise a c (w - x) ≤ c * Real.exp (-(a * (3 / 4 * w ^ 2 - 3 * M ^ 2))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hh ha.le))) hc.le
    have hq0 : 0 ≤ q w x := mul_nonneg (sq_nonneg _) (hpos w).le
    rw [Real.norm_of_nonneg hq0]
    calc
      q w x = noise a c (w - x) ^ 2 / marginal ν a c w := by
        dsimp [q]
        field_simp [(hpos w).ne']
      _ ≤ (c * Real.exp (-(a * (3 / 4 * w ^ 2 - 3 * M ^ 2)))) ^ 2 / lo w := by
        apply div_le_div₀ (sq_nonneg _) _ (mul_pos hc (Real.exp_pos _)) (hlo w)
        exact pow_le_pow_left₀ (mul_nonneg hc.le (Real.exp_nonneg _)) hhi _
      _ = b w := by
        dsimp [lo, b]
        rw [mul_pow, ← Real.exp_nat_mul,
          show c ^ 2 * Real.exp (↑(2 : ℕ) * -(a * (3 / 4 * w ^ 2 - 3 * M ^ 2))) /
            (c * Real.exp (-(a * (5 / 4 * w ^ 2 + 5 * M ^ 2)))) =
            c * (Real.exp (↑(2 : ℕ) * -(a * (3 / 4 * w ^ 2 - 3 * M ^ 2))) /
              Real.exp (-(a * (5 / 4 * w ^ 2 + 5 * M ^ 2)))) by field_simp]
        rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
  have hb : Integrable b volume :=
    by
      simpa [b, neg_mul] using
        (integrable_exp_neg_mul_sq (show 0 < a / 4 by positivity)).const_mul
          (c * Real.exp (11 * a * M ^ 2))
  apply hb.mono' hq.integral_prod_right.aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  calc
    ‖∫ x, q w x ∂ν‖ ≤ ∫ x, ‖q w x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, b w ∂ν := by
      have hi : Integrable (q w) ν :=
        (integrable_const _).mono' ((hq.comp_measurable (by fun_prop : Measurable fun x : ℝ ↦ (w, x))).aestronglyMeasurable)
          (hbound w)
      exact integral_mono_ae hi.norm (integrable_const _) (hbound w)
    _ = _ := by simp
