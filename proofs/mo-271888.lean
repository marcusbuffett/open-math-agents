import OMAStatements.S_mo_271888

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_271888.main := by
  intro γ hγ hn
  dsimp only
  let f (t : ℝ) := deriv γ t / γ t
  let A (t : ℝ) := ∫ u in (0 : ℝ)..t, f u
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    hγ.continuous_deriv_one.continuousOn.div hγ.continuous.continuousOn hn
  have hm : StronglyMeasurable f :=
    (hγ.continuous_deriv_one.measurable.div hγ.continuous.measurable).stronglyMeasurable
  have hi : IntervalIntegrable f volume 0 1 :=
    hc.intervalIntegrable_of_Icc h01
  have hA : ContinuousOn A (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le h01] using intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
  have hdA (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt A (f t) t := by
    have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 1 := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le h01]
      exact Icc_subset_Icc_right ht.2.le
    apply intervalIntegral.integral_hasDerivAt_right (hi.mono_set hs) hm.stronglyMeasurableAtFilter
    exact (hc t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  let Q (t : ℝ) := γ t * Complex.exp (-A t)
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    hγ.continuous.continuousOn.mul (Complex.continuous_exp.comp_continuousOn hA.neg)
  have hdQ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt Q 0 t := by
    have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
    have hdγ := (hdiff t).hasDerivAt
    have h := hdγ.mul ((hdA t ht).neg.cexp)
    convert h using 1 <;> try rfl
    simp only [f]
    field_simp [hn t ⟨ht.1.le, ht.2.le⟩]
    ring
  have hends := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hQ
    (f' := fun _ => (0 : ℂ)) hdQ (intervalIntegrable_const)
  have heq : γ 1 * Complex.exp (-A 1) = γ 0 := by
    have hz : Q 1 - Q 0 = 0 := by simpa only [intervalIntegral.integral_zero] using hends.symm
    simpa [Q, A] using sub_eq_zero.mp hz
  have ha : Complex.exp (A 1) = γ 1 / γ 0 := by
    rw [eq_div_iff (hn 0 (by simp))]
    rw [Complex.exp_neg] at heq
    rw [mul_comm]
    exact ((mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp heq).symm
  have hr : γ 1 / γ 0 ≠ 0 := div_ne_zero (hn 1 (by simp)) (hn 0 (by simp))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (ha.trans (Complex.exp_log hr).symm)
  refine ⟨k, hk, ?_⟩
  intro hc'
  change ‖A 1 - _‖ ≤ _
  rw [hk, add_sub_cancel_right]
  have h := Complex.norm_log_one_add_half_le_self hc'
  simpa [add_sub_cancel] using h
