import OMAStatements.S_mo_360529
import Mathlib

open Complex MeasureTheory Set Filter
open scoped FourierTransform

private theorem indicator_integrable (a b : ℝ) (c : ℂ) :
    Integrable ((Ioc a b).indicator (fun _ => c)) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp [Real.volume_Ioc])

private theorem indicator_fourier {a b : ℝ} (hab : a ≤ b) (c : ℂ) {w : ℝ}
    (hw : w ≠ 0) :
    ‖𝓕 ((Ioc a b).indicator (fun _ => c)) w‖ ≤ ‖c‖ / Real.pi / |w| := by
  let k : ℂ := (-2 * (Real.pi : ℂ) * (w : ℂ)) * I
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
      (ofReal_ne_zero.mpr hw)) I_ne_zero
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq (x : ℝ) : exp (↑(-2 * Real.pi * x * w) * I) •
      (Ioc a b).indicator (fun _ => c) x =
        (Ioc a b).indicator (fun x : ℝ => exp (k * x) * c) x := by
    by_cases hx : x ∈ Ioc a b
    · simp only [indicator_of_mem hx, smul_eq_mul]
      congr 2
      push_cast
      dsimp [k]
      ring
    · simp [indicator_of_notMem hx]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_mul_const, integral_exp_mul_complex hk, norm_mul, norm_div]
  have hnorm (t : ℝ) : ‖exp (k * t)‖ = 1 := by
    rw [norm_exp]
    have : (k * (t : ℂ)).re = 0 := by simp [k, mul_re, mul_im]
    simp [this]
  have hbnd := norm_sub_le (exp (k * b)) (exp (k * a))
  rw [hnorm a, hnorm b] at hbnd
  have hkn : ‖k‖ = 2 * Real.pi * |w| := by
    simp [k, abs_of_nonneg Real.pi_pos.le]
  rw [hkn]
  calc
    _ ≤ (1 + 1) / (2 * Real.pi * |w|) * ‖c‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbnd (by positivity)) (norm_nonneg _)
    _ = _ := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hw]; ring

private theorem memLp_of_inv_decay (F : ℝ → ℂ) (hcont : Continuous F)
    (C p : ℝ) (hC : 0 ≤ C) (hp : 1 < p)
    (decay : ∀ x ≠ 0, ‖F x‖ ≤ C / |x|) :
    MemLp F (ENNReal.ofReal p) := by
  have hp₀ : 0 < p := by linarith
  apply (integrable_norm_rpow_iff (p := ENNReal.ofReal p) hcont.aestronglyMeasurable
    (by simp [hp₀]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp₀.le]
  let G : ℝ → ℝ := fun x => ‖F x‖ ^ p
  change Integrable G
  have hG : Continuous G := hcont.norm.rpow_const (fun _ => Or.inr hp₀.le)
  have hmid : IntegrableOn G (Icc (-1) 1) := hG.continuousOn.integrableOn_Icc
  have hr : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hr' : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi (-(-1 : ℝ))) := by
    simpa only [neg_neg] using hr
  have hleft : IntegrableOn (fun x : ℝ => (-x) ^ (-p)) (Iio (-1)) :=
    IntegrableOn.comp_neg_Iio (c := (-1 : ℝ)) hr'
  have hbound (x : ℝ) (hx : x ≠ 0) :
      G x ≤ (C) ^ p * |x| ^ (-p) := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (decay x hx) hp₀.le
    rw [Real.div_rpow (hC) (abs_nonneg x), div_eq_mul_inv,
      ← Real.rpow_neg (abs_nonneg x)] at h
    exact h
  have hp_tail : IntegrableOn G (Ioi 1) := by
    apply (hr.const_mul ((C) ^ p)).mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G x from Real.rpow_nonneg (norm_nonneg _) _)]
    simpa only [abs_of_nonneg hx₀.le] using hbound x hx₀.ne'
  have hn_tail : IntegrableOn G (Iio (-1)) := by
    apply (hleft.const_mul ((C) ^ p)).mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx₀ : x < 0 := lt_trans hx (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G x from Real.rpow_nonneg (norm_nonneg _) _)]
    simpa only [abs_of_neg hx₀] using hbound x hx₀.ne
  have hunion : Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h | h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt x 1 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'
  rw [← integrableOn_univ, ← hunion]
  exact (hn_tail.union hmid).union hp_tail

private theorem indicator_fourier_memLp (a b : ℝ) (c : ℂ) (p : ℝ) (hp : 1 < p) :
    MemLp (𝓕 ((Ioc a b).indicator (fun _ => c))) (ENNReal.ofReal p) := by
  by_cases hab : a ≤ b
  swap
  · rw [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hab)), indicator_empty]
    have hz : 𝓕 (0 : ℝ → ℂ) = 0 := by ext x; simp [Real.fourier_eq]
    change MemLp (𝓕 (0 : ℝ → ℂ)) _
    rw [hz]
    exact MemLp.zero
  let F : ℝ → ℂ := 𝓕 ((Ioc a b).indicator (fun _ => c))
  have hcont : Continuous F := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (indicator_integrable a b c)
  exact memLp_of_inv_decay F hcont (‖c‖ / Real.pi) p (by positivity) hp
    (fun _ hx => indicator_fourier hab c hx)

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  classical
  have hfeq : f = ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) := by
    funext x
    simpa only [Finset.sum_apply] using hf x
  rw [hfeq]
  clear f hfeq hf
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : 𝓕 (0 : ℝ → ℂ) = 0 := by ext x; simp [Real.fourier_eq]
    rw [hz]
    exact MemLp.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs : Integrable (∑ j ∈ s, (Ioc (a j) (b j)).indicator (fun _ => c j)) :=
      integrable_finsetSum' s (fun j _ => indicator_integrable (a j) (b j) (c j))
    have hlin : 𝓕 (((Ioc (a i) (b i)).indicator fun _ => c i) +
        ∑ j ∈ s, (Ioc (a j) (b j)).indicator (fun _ => c j)) =
        𝓕 ((Ioc (a i) (b i)).indicator fun _ => c i) +
        𝓕 (∑ j ∈ s, (Ioc (a j) (b j)).indicator (fun _ => c j)) :=
      VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (indicator_integrable (a i) (b i) (c i)) hs
    rw [hlin]
    exact (indicator_fourier_memLp (a i) (b i) (c i) p hp).add ih
