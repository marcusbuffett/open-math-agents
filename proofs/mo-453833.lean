import OMAStatements.S_mo_453833

open MeasureTheory Set OMA.S_mo_453833

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let p : ℝ → ℝ → ℝ := fun y ω => if y = ω then 0 else eventIndicator ω
  have hevent : Measurable eventIndicator := measurable_const.indicator measurableSet_Ioo
  have hi : Integrable eventIndicator μ := by
    have : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp [μ, Real.volume_Icc]
    exact (integrable_const 1).indicator measurableSet_Ioo
  have hX : fieldAt 0 = id := by funext ω; simp [fieldAt]
  have hobs (loc : ℝ → ℝ) (hloc : Measurable loc) :
      observations loc = (inferInstance : MeasurableSpace ℝ) := by
    let k : ℝ → ℝ × ℝ := fun ω => (fieldAt (loc ω) ω, fieldAt 0 ω)
    have hk : Measurable k := (measurable_id.add hloc).prodMk (hX ▸ measurable_id)
    apply le_antisymm hk.comap_le
    calc
      (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.comap (Prod.snd ∘ k) inferInstance := by
        have h : Prod.snd ∘ k = id := by funext ω; simp [k, fieldAt]
        rw [h, MeasurableSpace.comap_id]
      _ = (MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace ℝ)).comap k :=
        MeasurableSpace.comap_comp.symm
      _ ≤ _ := MeasurableSpace.comap_mono measurable_snd.comap_le
  have hcond (loc : ℝ → ℝ) (hloc : Measurable loc) :
      μ[eventIndicator | observations loc] = eventIndicator := by
    rw [hobs loc hloc]
    exact condExp_of_stronglyMeasurable le_rfl hevent.stronglyMeasurable hi
  have hmX : Measurable (fieldAt 0) := hX ▸ measurable_id
  refine ⟨fun ω => continuous_const.add continuous_id, hmX, p, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      measurable_const (hevent.comp measurable_snd)
  · intro y
    rw [hcond _ measurable_const]
    have hne : ∀ᵐ ω ∂μ, ω ≠ y := by simp [ae_iff]
    filter_upwards [hne] with ω hω
    simp [p, Ne.symm hω]
  · rw [hcond _ hmX, hX]
    intro h
    have he : ∀ᵐ ω ∂μ, ω ∉ Ioo (0 : ℝ) (1 / 2) := by
      filter_upwards [h] with ω hω
      intro hw
      simp only [p, id_eq, if_pos rfl] at hω
      rw [eventIndicator, Set.indicator_of_mem hw] at hω
      norm_num at hω
    have hz : μ (Ioo (0 : ℝ) (1 / 2)) = 0 := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using he
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 := by
      intro a ha
      exact ⟨ha.1.le, ha.2.le.trans (by norm_num)⟩
    rw [show μ = volume.restrict (Icc (0 : ℝ) 1) from rfl,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo] at hz
    norm_num at hz
