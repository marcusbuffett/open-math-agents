import OMAStatements.S_mo_205906
import Mathlib

open MeasureTheory Set OMA.S_mo_205906

private theorem sum_moments (a b σ l : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (1 / (2 * Real.pi)) * ((-l) ^ n / (n.factorial : ℝ) * moment a b σ n))
      ((1 / (2 * Real.pi)) *
        (∫ x in Ioi (0 : ℝ), kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b)))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let z (x : ℝ) := a * x ^ 2 + b
  let B (x : ℝ) := x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)) / (σ * Real.sqrt b)
  let c := |l| / b
  let f (n : ℕ) (x : ℝ) := kernel a b σ x * ((-l / z x) ^ n / (n.factorial : ℝ))
  have hz (x : ℝ) : b ≤ z x := by dsimp [z]; nlinarith [mul_nonneg ha (sq_nonneg x)]
  have hzp (x : ℝ) : 0 < z x := hb.trans_le (hz x)
  have hB : Integrable B μ := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_sq
      (s := 2) (b := (σ ^ 2)⁻¹) (by positivity) (by norm_num)
    convert hh.div_const (σ * Real.sqrt b) using 2
    simp [B, div_eq_mul_inv, mul_comm]
  have hfmeas (n : ℕ) : Measurable (f n) := by
    unfold f kernel z
    fun_prop
  have hbnd (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ (c ^ n / (n.factorial : ℝ)) * B x := by
    have hK : 0 ≤ kernel a b σ x := by unfold kernel; positivity
    have hK' : kernel a b σ x ≤ B x := by
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos hσ (Real.sqrt_pos.2 hb))
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hz x)) hσ.le
    have hquot : |-l / z x| ≤ c := by
      rw [abs_div, abs_neg, abs_of_pos (hzp x)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hb (hz x)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
    rw [mul_comm (kernel a b σ x)]
    exact mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hquot _) (by positivity))
      hK' hK (by dsimp [c]; positivity)
  have hfi (n : ℕ) : Integrable (f n) μ :=
    ((hB.const_mul (c ^ n / (n.factorial : ℝ))).mono' (hfmeas n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbnd n)))
  have hsum : Summable fun n ↦ ∫ x, ‖f n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) ?_
      ((Real.summable_pow_div_factorial c).mul_right (∫ x, B x ∂μ))
    intro n
    rw [← integral_const_mul]
    exact integral_mono (hfi n).norm (hB.const_mul _) (hbnd n)
  have hcoeff (n : ℕ) :
      (∫ x, f n x ∂μ) = (-l) ^ n / (n.factorial : ℝ) * moment a b σ n := by
    rw [moment, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f, div_pow, z]
    ring
  have hval (x : ℝ) : (∑' n, f n x) = kernel a b σ x * Real.exp (-l / z x) := by
    simp only [f, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs := hasSum_integral_of_summable_integral_norm hfi hsum
  simp only [hcoeff, hval] at hs
  exact hs.mul_left _

theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  intro a b σ l ha hb hσ
  refine ⟨sum_moments a b σ l ha hb hσ, ?_⟩
  intro hap n c
  let g (u : ℝ) := Real.sqrt u * Real.exp (-(u / σ ^ 2)) /
    (2 * σ * Real.sqrt (a * u + b) * (a * u + b) ^ n)
  have hc : 0 < c := div_pos hb hap
  have he (u : ℝ) : a * (c * u) + b = b * (1 + u) := by
    have hh : a * c = b := by dsimp [c]; field_simp
    rw [← mul_assoc, hh]
    ring
  calc
    moment a b σ n = ∫ u in Ioi (0 : ℝ), g u := by
      rw [← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2), moment]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : 0 < x := hx
      norm_num [g, kernel, Real.rpow_two, Real.sqrt_sq_eq_abs, abs_of_pos hx', smul_eq_mul]
      ring
    _ = ∫ u in Ioi (0 : ℝ), c * g (c * u) := by
      have hh := (integral_comp_mul_left_Ioi' g 0 hc).symm
      simpa only [mul_zero, smul_eq_mul, integral_const_mul] using hh
    _ = _ := by
      rw [tricomiKernelIntegral, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu' : 0 < u := hu
      have hexp : -(c * u / σ ^ 2) = -(c / σ ^ 2 * u) := by ring
      simp only [g, he, Real.sqrt_mul hc.le, Real.sqrt_mul hb.le, mul_pow, hexp]
      ring
