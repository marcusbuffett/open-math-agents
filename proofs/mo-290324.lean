import OMAStatements.S_mo_290324
import Mathlib

open Filter MeasureTheory Set Real OMA.S_mo_290324
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb₁ hb₀
  have hπ : 0 ≤ 2 * π := by positivity
  have moment (d : ℕ) : (∫ x in (0 : ℝ)..2 * π, cos x ^ d) = cosineMoment d := by
    have hper : Function.Periodic (fun x => sin x ^ d) (2 * π) :=
      fun x => congrArg (fun t : ℝ => t ^ d) (sin_periodic x)
    have shift : (∫ x in (0 : ℝ)..2 * π, cos x ^ d) =
        ∫ x in (0 : ℝ)..2 * π, sin x ^ d := by
      calc
        (∫ x in (0 : ℝ)..2 * π, cos x ^ d) =
            ∫ x in (0 : ℝ)..2 * π, sin (x + π / 2) ^ d := by
          simp only [sin_add_pi_div_two]
        _ = ∫ x in π / 2..π / 2 + 2 * π, sin x ^ d := by
          simpa [add_comm, add_left_comm, add_assoc] using
            (intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
              (fun x => sin x ^ d) (π / 2))
        _ = ∫ x in (0 : ℝ)..2 * π, sin x ^ d := by
          simpa using hper.intervalIntegral_add_eq (π / 2) 0
    have hcont : Continuous (fun x => sin x ^ d) := continuous_sin.pow d
    rw [shift, two_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (π + π))]
    have hhalf : (∫ x in π..π + π, sin x ^ d) = (-1 : ℝ) ^ d * ∫ x in (0 : ℝ)..π, sin x ^ d := by
      rw [← intervalIntegral.integral_const_mul]
      calc
        (∫ x in π..π + π, sin x ^ d) = ∫ x in (0 : ℝ)..π, sin (x + π) ^ d := by
          simpa using (intervalIntegral.integral_comp_add_right (a := 0) (b := π)
            (fun x => sin x ^ d) π).symm
        _ = _ := by
          congr 1
          funext x
          rw [sin_add_pi, neg_pow]
    rw [hhalf]
    rcases Nat.even_or_odd' d with ⟨n, rfl | rfl⟩
    · have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      have hsign : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
      rw [cosineMoment, if_pos hmod, hdiv, hsign, one_mul, integral_sin_pow_even]
      ring
    · have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hsign : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [cosineMoment, if_neg hmod, hsign, neg_one_mul, add_neg_cancel]
  let coeff (ij : ℕ × ℕ) : ℝ :=
    ((-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) * (-b) ^ ij.2
  let F (ij : ℕ × ℕ) (x : ℝ) : ℝ := coeff ij * cos x ^ (2 * ij.1 + 1 + ij.2)
  have ha (x : ℝ) : Summable fun n : ℕ =>
      ‖(-1) ^ n * x ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)‖ := by
    have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro i j hij
      dsimp at hij
      omega
    have h := (Real.summable_pow_div_factorial |x|).comp_injective hi
    simpa [Function.comp_def, Real.norm_eq_abs, abs_div, abs_mul, abs_pow] using h
  have hbase : ‖-b‖ < 1 := by
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have hb (x : ℝ) : ‖-b * cos x‖ < 1 := by
    rw [norm_mul]
    calc
      ‖-b‖ * ‖cos x‖ ≤ ‖-b‖ * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one x) (norm_nonneg _)
      _ < 1 := by simpa using hbase
  have hgeom (x : ℝ) : Summable fun n : ℕ => ‖(-b * cos x) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hb x)
  have hpoint (x : ℝ) :
      HasSum (fun ij => F ij x) (sin (a * cos x) / (1 + b * cos x)) := by
    let f (n : ℕ) := (-1 : ℝ) ^ n * (a * cos x) ^ (2 * n + 1) /
      (Nat.factorial (2 * n + 1) : ℝ)
    let g (n : ℕ) := (-b * cos x) ^ n
    have hfg : (fun ij : ℕ × ℕ => F ij x) = fun ij => f ij.1 * g ij.2 := by
      funext ij
      simp only [F, coeff, f, g, mul_pow, pow_add]
      ring
    rw [hfg]
    have hvalue : (∑' ij : ℕ × ℕ, f ij.1 * g ij.2) =
        sin (a * cos x) / (1 + b * cos x) := by
      rw [← tsum_mul_tsum_of_summable_norm (ha (a * cos x)) (hgeom x)]
      rw [(hasSum_sin (a * cos x)).tsum_eq, (hasSum_geometric_of_norm_lt_one (hb x)).tsum_eq]
      rw [div_eq_mul_inv]
      congr 2
      ring
    rw [← hvalue]
    exact (summable_mul_of_summable_norm (ha (a * cos x)) (hgeom x)).hasSum
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hsum : Summable fun ij => ‖coeff ij‖ := by
    exact (ha a).mul_norm (by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hbase)
  have hμ : IsFiniteMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hs := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (fun ij _ => ‖coeff ij‖)
    (fun ij => (continuous_const.mul (continuous_cos.pow _)).aestronglyMeasurable)
    (fun ij => Eventually.of_forall fun x => by
      rw [show F ij x = coeff ij * cos x ^ (2 * ij.1 + 1 + ij.2) from rfl, norm_mul, norm_pow]
      have hcos : ‖cos x‖ ≤ 1 := abs_cos_le_one x
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hcos)
        (norm_nonneg (coeff ij)))
    (Eventually.of_forall fun _ => hsum)
    (integrable_const _)
    (Eventually.of_forall hpoint)
  rw [intervalIntegral.integral_of_le hπ]
  change HasSum (fun ij => coeff ij * cosineMoment (2 * ij.1 + 1 + ij.2)) _
  have hterms (ij : ℕ × ℕ) :
      (∫ x, F ij x ∂μ) = coeff ij * cosineMoment (2 * ij.1 + 1 + ij.2) := by
    change (∫ x, coeff ij * cos x ^ (2 * ij.1 + 1 + ij.2) ∂μ) = _
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hπ, moment]
  simpa only [hterms] using hs
