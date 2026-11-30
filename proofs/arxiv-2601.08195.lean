import OMAStatements.S_arxiv_2601_08195

open Filter Topology OMA.S_arxiv_2601_08195

private theorem weight_limits :
    Tendsto firstWeight atTop (𝓝 1) ∧ Tendsto secondWeight atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hu := tendsto_inv_atTop_zero.comp hn
  have hsq := hu.pow 2
  constructor
  · change Tendsto (fun n : ℕ => √(1 + (((n : ℝ) + 1)⁻¹)^2)) atTop (𝓝 1)
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.add hsq : Tendsto (fun n : ℕ => 1 + (((n : ℝ) + 1)⁻¹)^2)
        atTop (𝓝 (1 + 0^2)))
  · change Tendsto (fun n : ℕ => √(1 + 5 * (((n : ℝ) + 1)⁻¹)^2)) atTop (𝓝 1)
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (hsq.const_mul 5) :
        Tendsto (fun n : ℕ => 1 + 5 * (((n : ℝ) + 1)⁻¹)^2)
          atTop (𝓝 (1 + 5 * 0^2)))

private theorem geometric_limit : Tendsto geometricWeight atTop (𝓝 1) := by
  change Tendsto (fun n => (firstWeight n * secondWeight n) ^ (1 / 3 : ℝ)) atTop (𝓝 1)
  simpa using
    (weight_limits.1.mul weight_limits.2).rpow_const (p := (1/3 : ℝ)) (by norm_num)

private theorem diagonal_limit (i : Fin 3) :
    Tendsto (fun n => diagonal n i) atTop (𝓝 1) := by
  fin_cases i
  · simp [diagonal]
  · simpa [diagonal, Pi.div_def] using weight_limits.1.div geometric_limit (by norm_num)
  · simpa [diagonal, Pi.div_def] using
      (weight_limits.1.mul weight_limits.2).div (geometric_limit.pow 2) (by norm_num)

private theorem rate_limit : Tendsto rate atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact hn.atTop_mul_pos (show 0 < (1/2 : ℝ) by norm_num) (geometric_limit.div_const 2)

private theorem phase₂ : (ω ^ 2 - 1).re = -3/2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [pow_two, ω, Complex.mul_re]
  nlinarith

private theorem phase_limit (z : ℂ) (hz : z.re = -3/2) :
    Tendsto (fun n => Complex.exp (z * rate n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, hz]
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (rate_limit.const_mul_atTop
    (show 0 < (3/2 : ℝ) by norm_num))
  convert h using 1
  funext n
  simp only [Function.comp_apply]
  congr 1
  ring

private theorem entry_limit (i j : Fin 3) :
    Tendsto (fun n => normalizedConjugator n i j) atTop (𝓝 1) := by
  have hd : Tendsto (fun n => ((diagonal n i / diagonal n j : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Pi.div_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((diagonal_limit i).div (diagonal_limit j) (by norm_num))
  have h₁ := (phase_limit (ω - 1) (by norm_num [ω])).mul_const
    (ω ^ ((3 + j.val - i.val) % 3))
  have h₂ := (phase_limit (ω ^ 2 - 1) phase₂).mul_const
    (ω ^ (2 * ((3 + j.val - i.val) % 3)))
  simpa [normalizedConjugator] using hd.mul ((tendsto_const_nhds.add h₁).add h₂ :
    Tendsto (fun n => 1 + Complex.exp ((ω - 1) * rate n) * ω ^ ((3 + j.val - i.val) % 3) +
      Complex.exp ((ω ^ 2 - 1) * rate n) * ω ^ (2 * ((3 + j.val - i.val) % 3)))
      atTop (𝓝 (1 + 0 * ω ^ ((3 + j.val - i.val) % 3) + 0 * ω ^ (2 * ((3 + j.val - i.val) % 3)))))

private theorem noProjection : ¬ cyclicThreeProjection := by
  rintro ⟨scale, A, hlim, hne, _, χ, _, hχ, heigen⟩
  have hrows (i j : Fin 3) : A i j = A 0 j := by
    have h₁ := (hlim i j).mul (entry_limit 0 j)
    have h₂ := (hlim 0 j).mul (entry_limit i j)
    have heq (n : ℕ) :
        normalizedConjugator n i j * scale n j * normalizedConjugator n 0 j =
          normalizedConjugator n 0 j * scale n j * normalizedConjugator n i j := by ring
    simpa using tendsto_nhds_unique (h₁.congr heq) h₂
  apply hne
  ext i j
  have h := heigen 0 j
  rw [hrows (0 + 1) j] at h
  have hz : (χ - 1) * A 0 j = 0 := by linear_combination -h
  simpa [hrows i j, sub_ne_zero.mpr hχ] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_08195.main) := by
  exact noProjection
