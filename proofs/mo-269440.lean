import OMAStatements.S_mo_269440

open MeasureTheory Set OMA.S_mo_269440

theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  let u : ℝ → ℝ := ({(1 / 2 : ℝ)} : Set ℝ).indicator (fun _ => 1)
  have hz : ∀ᵐ t : ℝ ∂volume, u t = 0 := by
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with t ht
    exact Set.indicator_of_notMem (show t ∉ ({(1 / 2 : ℝ)} : Set ℝ) from ht) _
  refine ⟨u, ⟨measurable_const.indicator (measurableSet_singleton _), ?_⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ ({(1 / 2 : ℝ)} : Set ℝ)
    · exact Or.inr (Set.indicator_of_mem ht _)
    · exact Or.inl (Set.indicator_of_notMem ht _)
  · intro v hv
    rw [intervalIntegral.integral_congr_ae
      (μ := volume) (g := fun _ => (0 : ℝ)) (hz.mono (fun _ h _ => h)),
      intervalIntegral.integral_const]
    simp only [smul_zero]
    apply intervalIntegral.integral_nonneg_of_forall zero_le_one
    intro t
    rcases hv.2 t with ht | ht <;> simp [ht]
  · intro κ hκ
    filter_upwards [ae_restrict_of_ae hz (s := Icc (0 : ℝ) 1)] with t ht
    intro v hv
    rcases hv with rfl | rfl <;> simp [ht, hκ.le]
  · intro κ hκ
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro h
    have h' := h 0 (Or.inl rfl)
    simp [u] at h'
    linarith
