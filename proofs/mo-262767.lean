import OMAStatements.S_mo_262767
import Mathlib

open OMA.S_mo_262767

open MeasureTheory

lemma ball_area (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (Metric.ball (0 : ℂ) r) = r ^ 2 * Real.pi := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  rfl

lemma disk_integral_bound (ζ : ℂ) (hζ : ‖ζ‖ = 1 / 16) :
    (∫ z in Metric.ball (0 : ℂ) 1, ‖z - ζ‖) ≤ (15 / 16) * Real.pi := by
  let B := Metric.ball (0 : ℂ) 1
  let S := Metric.ball (0 : ℂ) (1 / 2)
  let g : ℂ → ℝ := fun z => ‖z - ζ‖
  have hs : S ⊆ B := Metric.ball_subset_ball (by norm_num)
  have hi : IntegrableOn g B := by
    have hcont : Continuous g := (continuous_id.sub continuous_const).norm
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  have hc (c : ℝ) : IntegrableOn (fun _ : ℂ => c) B := by
    exact integrableOn_const (by
      change volume (Metric.ball (0 : ℂ) 1) ≠ ⊤
      rw [Complex.volume_ball]
      simp)
  have hsmall :
      (∫ z in S, g z) ≤ ∫ _ : ℂ in S, (9 / 16 : ℝ) := by
    refine setIntegral_mono_on (hi.mono_set hs) ((hc _).mono_set hs)
      measurableSet_ball ?_
    intro z hz
    have hnorm : ‖z‖ < 1 / 2 := by simpa [S, Metric.mem_ball, dist_zero_right] using hz
    have hg := norm_sub_le z ζ
    rw [hζ] at hg
    dsimp [g]
    linarith
  have hlarge :
      (∫ z in B \ S, g z) ≤ ∫ _ : ℂ in B \ S, (17 / 16 : ℝ) := by
    refine setIntegral_mono_on (hi.mono_set Set.sdiff_subset)
      ((hc _).mono_set Set.sdiff_subset) (measurableSet_ball.diff measurableSet_ball) ?_
    intro z hz
    have hnorm : ‖z‖ < 1 := by
      simpa [B, Metric.mem_ball, dist_zero_right] using hz.1
    have hg := norm_sub_le z ζ
    rw [hζ] at hg
    dsimp [g]
    linarith
  rw [setIntegral_sdiff measurableSet_ball (hc _) hs] at hlarge
  have hsum := add_le_add hsmall hlarge
  have hsplit := integral_inter_add_sdiff (t := S) measurableSet_ball hi
  rw [Set.inter_eq_right.mpr hs] at hsplit
  rw [hsplit] at hsum
  unfold B S at hsum
  simp only [setIntegral_const, smul_eq_mul, ball_area 1 zero_le_one,
    ball_area (1 / 2) (by norm_num)] at hsum
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262767.main) := by
  intro h
  let ζ : ℂ := (1 / 16 : ℝ)
  have hζ : ‖ζ‖ = 1 / 16 := by
    dsimp [ζ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  let f : ℂ → ℂ := fun z => z - 2 * ζ
  have hf : Differentiable ℂ f := differentiable_id.sub (differentiable_const _)
  specialize h Set.univ isOpen_univ (Set.subset_univ _) f hf.differentiableOn ζ
    (by rw [hζ]; norm_num) (by rw [hζ]; norm_num) (Set.subset_univ _)
  have h1 : f ζ = -ζ := by dsimp [f]; ring
  have h2 : f (2 * ζ) = 0 := sub_self _
  have h3 (z : ℂ) : f (z + ζ) = z - ζ := by dsimp [f]; ring
  simp only [h1, h2, h3, norm_neg, norm_zero, mul_zero, zero_add, hζ] at h
  have hh := mul_le_mul_of_nonneg_left (disk_integral_bound ζ hζ)
    (show 0 ≤ (1 / 16 : ℝ) / Real.pi by positivity)
  have hp : (1 / 16 : ℝ) / Real.pi * ((15 / 16) * Real.pi) = 15 / 256 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hp] at hh
  linarith
