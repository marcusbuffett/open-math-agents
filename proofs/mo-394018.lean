import OMAStatements.S_mo_394018

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_394018.main := by
  intro J y k x₀ hk hJ ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨s, hs, hJ'⟩ := hJ (ε / 2) hhalf
  obtain ⟨r, hr, hloc⟩ := Metric.continuousAt_iff.mp hk (ε / 2) hhalf
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro h hh hkh hpos hsupp harea hsmall
  let I := ∫ x, h x
  have hI : (∫ x, |h x|) = I := integral_congr_ae
    (Filter.Eventually.of_forall (fun x => abs_of_nonneg (hpos x)))
  have hrem := hJ' h hh (by rw [hI]; exact hsmall.trans_le (min_le_right _ _))
  rw [hI] at hrem
  have hpoint (x : ℝ) : ‖(k x - k x₀) * h x‖ ≤ (ε / 2) * h x := by
    by_cases hx : |x - x₀| < min r s
    · have hnear : dist x x₀ < r := by
        rw [Real.dist_eq]
        exact hx.trans_le (min_le_left _ _)
      have hclose : |k x - k x₀| ≤ ε / 2 := by
        simpa only [Real.dist_eq] using (hloc hnear).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos x)]
      exact mul_le_mul_of_nonneg_right hclose (hpos x)
    · simp [hsupp x (le_of_not_gt hx)]
  have hlin : |(∫ x, k x * h x) - k x₀ * I| ≤ ε / 2 * I := by
    have hi := norm_integral_le_of_norm_le (hh.const_mul (ε / 2))
      (Filter.Eventually.of_forall hpoint)
    simp_rw [sub_mul] at hi
    rw [integral_sub hkh (hh.const_mul (k x₀)), integral_const_mul, integral_const_mul,
      Real.norm_eq_abs] at hi
    exact hi
  have hadd : |J (y + h) - J y - k x₀ * I| ≤ ε * I := by
    calc
      _ = |(J (y + h) - J y - ∫ x, k x * h x) +
          ((∫ x, k x * h x) - k x₀ * I)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hrem, hlin])
  change |(J (y + h) - J y) / I - k x₀| ≤ ε
  have hIpos : 0 < I := harea
  rw [div_sub' hIpos.ne', abs_div, abs_of_pos hIpos]
  apply (div_le_iff₀ hIpos).mpr
  simpa only [mul_comm I (k x₀)] using hadd
