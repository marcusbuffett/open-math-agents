import OMAStatements.S_mo_129069

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hid : @Measurable Ω Ω m₀ m id := measurable_id.mono le_rfl hm
  let K : @Kernel Ω ℝ m inferInstance := @condDistrib Ω Ω ℝ _ _ _ m₀ m Y id μ _
  refine ⟨K, by dsimp [K]; infer_instance, ?_, ?_⟩
  · simpa [K] using condExp_ae_eq_integral_condDistrib' hid hY
  · intro A B hA hB
    simpa [K, inter_comm] using
      setLIntegral_preimage_condDistrib hid hY.aemeasurable hB hA
