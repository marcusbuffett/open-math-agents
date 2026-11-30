import OMAStatements.S_mo_307775

open OMA.S_mo_307775 Set MeasureTheory intervalIntegral

private theorem coordinate (f : ℝ → ℝ) (L : ℝ) (hf : ContDiff ℝ 2 f)
    (h0 : f L = f 0) (h1 : deriv f L = deriv f 0) :
    (∫ t in 0..L, deriv f t ^ 2 + (f t - 1 / 2) * deriv (deriv f) t) = 0 := by
  have hdf := hf.differentiable (by norm_num)
  have hd2 := hf.differentiable_deriv_two
  have hi1 := (hf.continuous_deriv (by norm_num)).intervalIntegrable (μ := volume) 0 L
  have hi2 := (hf.deriv' (n := 1)).continuous_deriv_one.intervalIntegrable (μ := volume) 0 L
  have hi := integral_deriv_mul_eq_sub (a := 0) (b := L)
    (u := fun t => f t - 1 / 2) (v := deriv f)
    (fun t _ => (hdf t).hasDerivAt.sub_const _)
    (fun t _ => (hd2 t).hasDerivAt) hi1 hi2
  simpa [h0, h1, pow_two] using hi

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro f g L C hL hC hf hg hf0 hg0 hf1 hg1 hrange hspeed hcurv
  let W := curved f g
  let A : ℝ → ℝ := fun t =>
    -(f t - 1 / 2) * deriv (deriv f) t - (g t - 1 / 2) * deriv (deriv g) t
  have hff := (hf.deriv' (n := 1)).continuous_deriv_one
  have hgg := (hg.deriv' (n := 1)).continuous_deriv_one
  have hA : Continuous A :=
    ((hf.continuous.sub continuous_const).neg.mul hff).sub
      ((hg.continuous.sub continuous_const).mul hgg)
  have hW : MeasurableSet W :=
    ((isClosed_eq hff continuous_const).isOpen_compl.measurableSet).union
      ((isClosed_eq hgg continuous_const).isOpen_compl.measurableSet)
  have hI : IntervalIntegrable (W.indicator (fun _ : ℝ => (1 : ℝ))) volume 0 L :=
    ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator hW,
      (intervalIntegrable_const (c := (1 : ℝ))).2.indicator hW⟩
  have hj : (∫ t in 0..L, deriv f t ^ 2 + (f t - 1 / 2) * deriv (deriv f) t) +
      (∫ t in 0..L, deriv g t ^ 2 + (g t - 1 / 2) * deriv (deriv g) t) = 0 := by
    rw [coordinate f L hf hf0 hf1, coordinate g L hg hg0 hg1, add_zero]
  have hfc : Continuous (fun t => deriv f t ^ 2 + (f t - 1 / 2) * deriv (deriv f) t) :=
    ((hf.continuous_deriv (by norm_num)).pow 2).add
      ((hf.continuous.sub continuous_const).mul hff)
  have hgc : Continuous (fun t => deriv g t ^ 2 + (g t - 1 / 2) * deriv (deriv g) t) :=
    ((hg.continuous_deriv (by norm_num)).pow 2).add
      ((hg.continuous.sub continuous_const).mul hgg)
  have hE : (∫ t in 0..L, 1 - A t) = 0 := by
    rw [← integral_add (hfc.intervalIntegrable (μ := volume) 0 L) (hgc.intervalIntegrable (μ := volume) 0 L)] at hj
    refine (integral_congr ?_).trans hj
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    dsimp [A]
    linarith only [hspeed t ht]
  rw [integral_sub intervalIntegrable_const (hA.intervalIntegrable (μ := volume) 0 L), intervalIntegral.integral_const] at hE
  have hEq : (∫ t in 0..L, A t) = L := by simpa using (sub_eq_zero.mp hE).symm
  change L ≤ C * (∫ t in 0..L, W.indicator (fun _ => (1 : ℝ)) t)
  rw [← intervalIntegral.integral_const_mul]
  conv_lhs => rw [← hEq]
  apply integral_mono_on hL.le (hA.intervalIntegrable (μ := volume) 0 L) (hI.const_mul C)
  intro t ht
  by_cases hmem : t ∈ W
  · rw [indicator_of_mem hmem, mul_one]
    obtain ⟨⟨hflo, hfhi⟩, ⟨hglo, hghi⟩⟩ := hrange t ht
    have hau : |f t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hav : |g t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hff' : |deriv (deriv f) t| ≤ C := by
      rw [← sq_le_sq₀ (abs_nonneg _) hC, sq_abs]
      nlinarith [hcurv t ht, sq_nonneg (deriv (deriv g) t)]
    have hgg' : |deriv (deriv g) t| ≤ C := by
      rw [← sq_le_sq₀ (abs_nonneg _) hC, sq_abs]
      nlinarith [hcurv t ht, sq_nonneg (deriv (deriv f) t)]
    have hb (u v : ℝ) (hu : |u| ≤ 1 / 2) (hv : |v| ≤ C) : -(u * v) ≤ C / 2 := by
      have hb := mul_le_mul hu hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← abs_mul] at hb
      linarith only [neg_le_abs (u * v), hb]
    dsimp [A]
    linarith only [hb _ _ hau hff', hb _ _ hav hgg']
  · change ¬ (deriv (deriv f) t ≠ 0 ∨ deriv (deriv g) t ≠ 0) at hmem
    have he₁ : deriv (deriv f) t = 0 := by tauto
    have he₂ : deriv (deriv g) t = 0 := by tauto
    simp [A, indicator_of_notMem (show t ∉ W from hmem), he₁, he₂]
