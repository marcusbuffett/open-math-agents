import OMAStatements.S_mo_397000
import Mathlib

open Filter MeasureTheory Metric Set OMA.S_mo_397000

theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro X _ _ _ _ _ r hr
  have lower (ε : ℝ) : 1 ≤ openCoveringNumber X ε := by
    unfold openCoveringNumber
    refine le_iInf fun n => le_iInf fun hn => le_iInf fun _ => ?_
    exact_mod_cast hn
  constructor
  · constructor
    · rintro ⟨C, hC, hbound⟩ x δ hδ
      by_contra hfinite
      let radius (n : ℕ) : ℝ := δ / ((n : ℝ) + 1)
      let B (n : ℕ) : Set X := ball x (radius n)
      have hrad (n : ℕ) : 0 < radius n := by
        dsimp [radius]
        positivity
      have hanti : Antitone B := by
        intro m n hmn
        apply ball_subset_ball
        exact div_le_div_of_nonneg_left hδ.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      have hinter : (⋂ n, B n) = {x} := by
        ext y
        simp only [mem_iInter, mem_singleton_iff]
        constructor
        · intro hy
          by_contra hne
          have hdist : 0 < dist y x := dist_pos.mpr hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hdist hδ)
          have hlt : radius n < dist y x := by
            dsimp [radius]
            rw [div_eq_mul_one_div]
            simpa [mul_div_cancel₀, hδ.ne', mul_comm] using
              mul_lt_mul_of_pos_left hn hδ
          exact (not_lt_of_ge hlt.le) (hy n)
        · rintro rfl n
          exact mem_ball_self (hrad n)
      have hnull : NullSingletonClass (μH[r] : Measure X) :=
        Measure.nullSingletonClass_hausdorff X hr
      have hinf : (⨅ n, μH[r] (B n)) = 0 := by
        rw [← hanti.measure_iInter (fun _ => isOpen_ball.measurableSet.nullMeasurableSet)
          ⟨0, by simpa [B, radius] using hfinite⟩, hinter]
        exact hnull.measure_singleton x
      have hC0 : (C : ENNReal) ≠ 0 := by exact_mod_cast hC.ne'
      have hlo : (1 : ENNReal) ≤ ⨅ n, (C : ENNReal) * μH[r] (B n) := by
        apply le_iInf
        intro n
        refine (lower _).trans ((hbound _ (hrad n)).trans ?_)
        gcongr
        exact iInf_le _ x
      rw [← ENNReal.mul_iInf_of_ne hC0 ENNReal.coe_ne_top, hinf, mul_zero] at hlo
      exact (not_le_of_gt zero_lt_one) hlo
    · intro hall
      refine ⟨1, by norm_num, fun ε hε => ?_⟩
      simp [hall _ ε hε]
  · rintro ⟨κ, ε₀, hκ, hε₀, hb⟩
    let ε : ℝ := min (ε₀ / 2) ((1 / (2 * κ)) ^ (1 / r))
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hlt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
    have hpow : ε ^ r ≤ 1 / (2 * κ) := by
      have h := Real.rpow_le_rpow hε.le (min_le_right _ _) hr.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one] at h
    have hsmall : κ * ε ^ r ≤ 1 / 2 := by
      calc
        κ * ε ^ r ≤ κ * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left hpow hκ.le
        _ = 1 / 2 := by field_simp
    have hc := (lower ε).trans (hb ε ⟨hε, hlt⟩)
    have := hc.trans (ENNReal.ofReal_le_ofReal hsmall)
    norm_num at this
