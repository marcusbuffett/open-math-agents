import OMAStatements.S_arxiv_2203_10687

open MeasureTheory Metric OMA.S_arxiv_2203_10687

private theorem area_eq (m : ℕ) {r : ℝ} (hr : 0 < r) :
    surfaceArea m r =
      r ^ (m - 1) * (volume : Measure (Space m)).toSphere.real Set.univ := by
  have measurableDilation : Measurable (fun x : sphere (0 : Space m) 1 => r • (x : Space m)) :=
    (continuous_subtype_val.const_smul r).measurable
  unfold surfaceArea surface Measure.real
  rw [Measure.smul_apply, Measure.map_apply measurableDilation MeasurableSet.univ,
    Set.preimage_univ, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m hm r hr
  have hm' : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have hdim : Module.finrank ℝ (Space m) = m := by simp [Space]
  have hnt : Nontrivial (Space m) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have harea : surfaceArea m 1 = (m : ℝ) * ballVolume m 1 := by
    rw [area_eq m one_pos, one_pow, one_mul, Measure.toSphere_real_apply_univ, hdim]
    unfold ballVolume Measure.real
    rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ballVolume Measure.real
    rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_closedBall,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      hdim, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
  · rw [area_eq m hr, area_eq m one_pos, one_pow, one_mul]
  · rw [harea, mul_comm]
    symm
    exact mul_div_cancel_right₀ _ (by positivity)
  · intro k hk
    rw [harea]
    have hd : Module.finrank ℝ (Space m) = 2 * k := hdim.trans hk
    unfold ballVolume Measure.real
    rw [InnerProductSpace.volume_closedBall_of_dim_even hd, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity), mul_div_assoc]
  · intro k hk
    rw [harea]
    have hd : Module.finrank ℝ (Space m) = 2 * k + 1 := hdim.trans hk
    unfold ballVolume Measure.real
    rw [InnerProductSpace.volume_closedBall_of_dim_odd hd, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity), hdim]
    have hdf : m.doubleFactorial = m * (m - 2).doubleFactorial := by
      have h₀ : m - 2 + 2 = m := by omega
      conv_lhs => rw [← h₀, Nat.doubleFactorial_add_two]
      rw [h₀]
    rw [hdf, Nat.cast_mul]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hd0 : ((m - 2).doubleFactorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    field_simp
