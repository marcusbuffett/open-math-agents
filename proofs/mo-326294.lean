import OMAStatements.S_mo_326294

open MeasureTheory Filter OMA.S_mo_326294
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hp hfin hf
  have hex (n : ℕ) := hf.exist_eLpNorm_sub_le hfin.ne hp.le
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose g hsupport hsmooth hnorm using hex
  refine ⟨g, ?_, ?_⟩
  · intro n
    refine ⟨hsupport n, contDiff_infty.mp (hsmooth n) 2, ?_⟩
    intro k _
    have hc : Continuous (iteratedFDeriv ℝ k (g n)) :=
      (contDiff_infty.mp (hsmooth n) k).continuous_iteratedFDeriv'
    exact hc.bounded_above_of_compact_support ((hsupport n).iteratedFDeriv k)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) tendsto_const_nhds ?_ (fun _ => zero_le) ?_
    · simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n
      change eLpNorm (g n - f) p volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))
      rw [eLpNorm_sub_comm]
      exact hnorm n
