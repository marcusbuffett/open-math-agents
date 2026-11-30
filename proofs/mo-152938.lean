import OMAStatements.S_mo_152938

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun y : ℝ => y⁻¹, ?_, by simp [Real.volume_Ioo], ?_, ?_⟩
  · exact contDiffOn_id.inv fun x hx => (mem_Ioo.mp hx).1.ne'
  · intro H hH x hx
    let δ := min (x / 2) (H * x / 4)
    have hxpos : 0 < x := hx.1
    refine ⟨δ, lt_min (by positivity) (by positivity), ?_⟩
    intro r hr hrδ
    have hrx : r < x / 2 := hrδ.trans_le (min_le_left _ _)
    have hrH : r < H * x / 4 := hrδ.trans_le (min_le_right _ _)
    have hpoint (y : ℝ) (hy : y ∈ Metric.ball x r ∩ Ioo 0 1) :
        ENNReal.ofReal ‖y⁻¹‖ ≤ ENNReal.ofReal (2 / x) := by
      have hdist : |y - x| < r := by simpa [Real.dist_eq] using hy.1
      have hyx : x / 2 ≤ y := by linarith [(abs_lt.mp hdist).1]
      have hypos : 0 < y := hy.2.1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos)]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hypos hxpos).mpr (by linarith)
    calc
      _ ≤ ∫⁻ _ in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2 / x) :=
        setLIntegral_mono' (Metric.isOpen_ball.measurableSet.inter measurableSet_Ioo) hpoint
      _ = ENNReal.ofReal (2 / x) * volume (Metric.ball x r ∩ Ioo 0 1) :=
        setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 / x) * volume (Metric.ball x r) :=
        by
          apply mul_le_mul_of_nonneg_left _ bot_le
          exact measure_mono (μ := volume) inter_subset_left
      _ < ENNReal.ofReal H := by
        rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
        apply (ENNReal.ofReal_lt_ofReal_iff hH).mpr
        calc
          2 / x * (2 * r) = (4 * r) / x := by ring
          _ < H := (div_lt_iff₀ hxpos).mpr (by linarith)
  · by_contra hfinite
    have h : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) := by
      refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_norm _).mpr (lt_top_iff_ne_top.mpr hfinite)
    have hpow : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo 0 1) := by
      simpa only [Real.rpow_neg_one] using h
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow
    exact (lt_irrefl (-1 : ℝ)) this
