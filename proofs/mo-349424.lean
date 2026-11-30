import OMAStatements.S_mo_349424
import Mathlib

open MeasureTheory Set OMA.S_mo_349424
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_349424.main := by
  rintro ⟨C, hC, hb⟩
  let δ : ℝ := (16 * (Real.pi ^ 2 + 1) * (C + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have h₁ : 1 ≤ Real.pi ^ 2 + 1 := by nlinarith [sq_nonneg Real.pi]
    have h₂ : 1 ≤ C + 1 := by linarith
    norm_num
    nlinarith [mul_le_mul h₁ h₂ (by norm_num) (by positivity)]
  let L : ℝ := (2 * δ)⁻¹
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [le_inv_comm₀ zero_lt_one (by positivity)]
    norm_num
    linarith
  let a : Fin 2 → ℂ := fun n => if n = 0 then 1 else -1
  have upper : arcMean 2 a δ ≤ 8 * Real.pi ^ 2 * δ ^ 3 := by
    unfold arcMean
    have hone : (1 : Fin 2) ≠ 0 := by decide
    have hexp (θ : ℝ) :
        (∑ n : Fin 2, a n * Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * θ))) =
          1 - Complex.exp (Complex.I * ↑(2 * Real.pi * θ)) := by
      simp [Fin.sum_univ_two, a, hone, sub_eq_add_neg]
    simp_rw [hexp]
    have hcont : Continuous (fun θ : ℝ =>
        ‖(1 : ℂ) - Complex.exp (Complex.I * ↑(2 * Real.pi * θ))‖ ^ 2) := by fun_prop
    have hcompare : (∫ θ in -δ..δ,
        ‖(1 : ℂ) - Complex.exp (Complex.I * ↑(2 * Real.pi * θ))‖ ^ 2) ≤
        ∫ _ in -δ..δ, (2 * Real.pi * δ) ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont.intervalIntegrable _ _) (intervalIntegrable_const)
      intro θ hθ
      rw [norm_sub_rev]
      have habs : |θ| ≤ δ := abs_le.mpr ⟨hθ.1, hθ.2⟩
      have hb₁ := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
      have hb₂ : ‖2 * Real.pi * θ‖ ≤ 2 * Real.pi * δ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left habs (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) (hb₁.trans hb₂) _
    calc
      _ ≤ ∫ _ in -δ..δ, (2 * Real.pi * δ) ^ 2 := hcompare
      _ = 8 * Real.pi ^ 2 * δ ^ 3 := by simp [intervalIntegral.integral_const]; ring
  have lower : δ ^ 2 ≤ shortMean 2 a δ := by
    let U := Ico (-L) (1 - L)
    let V := Ioc (0 : ℝ) 1
    let f (x : ℝ) := ‖(δ : ℂ) * ∑ n : Fin 2,
        if x ≤ (n.val : ℝ) ∧ (n.val : ℝ) ≤ x + L then a n else 0‖ ^ 2
    have heq (x : ℝ) :
        f x = U.indicator (fun _ => δ ^ 2) x + V.indicator (fun _ => δ ^ 2) x := by
      have hone : (1 : Fin 2) ≠ 0 := by decide
      simp only [f, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        a, if_true, hone, if_false]
      have hu : x ∈ U ↔ (x ≤ 0 ∧ 0 ≤ x + L) ∧ ¬ (x ≤ 1 ∧ 1 ≤ x + L) := by
        change (-L ≤ x ∧ x < 1 - L) ↔ _
        constructor
        · intro h
          exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, fun h' => by linarith [h.2, h'.2]⟩
        · rintro ⟨h, hn⟩
          exact ⟨by linarith [h.2], by
            have hn' : x + L < 1 := lt_of_not_ge (fun hh => hn ⟨by linarith [h.1], hh⟩)
            linarith⟩
      have hv : x ∈ V ↔ ¬ (x ≤ 0 ∧ 0 ≤ x + L) ∧ (x ≤ 1 ∧ 1 ≤ x + L) := by
        change (0 < x ∧ x ≤ 1) ↔ _
        constructor
        · intro h
          exact ⟨fun h' => (not_le_of_gt h.1) h'.1, ⟨h.2, by linarith [h.1]⟩⟩
        · rintro ⟨hn, h⟩
          exact ⟨lt_of_not_ge (fun hh => hn ⟨hh, by linarith [h.2]⟩), h.1⟩
      simp only [indicator_apply, hu, hv]
      by_cases h₀ : x ≤ 0 ∧ 0 ≤ x + L <;> by_cases h₁ : x ≤ 1 ∧ 1 ≤ x + L <;>
        simp [h₀, h₁, Complex.norm_real, abs_of_pos hδ]
    have hu : Integrable (U.indicator (fun _ => δ ^ 2)) volume :=
      (integrable_indicator_iff (show MeasurableSet U from measurableSet_Ico)).2
        (integrableOn_const (by simp [U, Real.volume_Ico]))
    have hv : Integrable (V.indicator (fun _ => δ ^ 2)) volume :=
      (integrable_indicator_iff (show MeasurableSet V from measurableSet_Ioc)).2
        (integrableOn_const (by simp [V, Real.volume_Ioc]))
    change δ ^ 2 ≤ ∫ x, f x
    simp_rw [heq]
    rw [integral_add hu hv, integral_indicator_const _ measurableSet_Ico,
      integral_indicator_const _ measurableSet_Ioc]
    simp [measureReal_def, Real.volume_Ico, Real.volume_Ioc]
    positivity
  have hcoef : C * (8 * Real.pi ^ 2) * δ < 1 := by
    dsimp [δ]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith [sq_nonneg Real.pi, mul_nonneg hC (sq_nonneg Real.pi)]
  have hbad := lower.trans ((hb 2 a δ hδ).trans (mul_le_mul_of_nonneg_left upper hC))
  apply (not_lt_of_ge hbad)
  calc
    C * (8 * Real.pi ^ 2 * δ ^ 3) = (C * (8 * Real.pi ^ 2) * δ) * δ^2 := by ring
    _ < 1 * δ^2 := mul_lt_mul_of_pos_right hcoef (by positivity)
    _ = δ^2 := one_mul _
