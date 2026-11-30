import OMAStatements.S_mo_497559

open OMA.S_mo_497559
open scoped BigOperators

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have hsing (t : ℝ) (ht : Real.sin (t / 2) = 0) :
      Tendsto (fun k => fejer k t) atTop atTop := by
    simpa [fejer, ht] using (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨?_, hsing, ?_⟩
  · intro t ht
    have hlim : Tendsto (fun k : ℕ => (1 / Real.sin (t / 2) ^ 2) / (k : ℝ))
        atTop (nhds 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    refine squeeze_zero (fun k => ?_) (fun k => ?_) hlim
    · rw [fejer, if_neg ht]
      positivity
    · rw [fejer, if_neg ht]
      have hnum : Real.sin ((k : ℝ) * t / 2) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      calc
        _ ≤ (1 / (k : ℝ)) * (1 / Real.sin (t / 2) ^ 2) := by
          rw [div_pow]
          gcongr
        _ = _ := by ring
  · rintro ⟨F, hF⟩
    exact (not_tendsto_atTop_of_tendsto_nhds (hF 0)) (hsing 0 (by simp))
