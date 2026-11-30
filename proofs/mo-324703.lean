import OMAStatements.S_mo_324703

open MeasureTheory OMA.S_mo_324703
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  classical
  intro X Y _ _ _ _ n m _ _ x y γ
  let C := (sampleValues x) ×ˢ (sampleValues y)
  have sampleAE {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U]
      {k : ℕ} (s : Fin k → U) : ∀ᵐ a ∂empirical s, a ∈ sampleValues s := by
    unfold empirical
    apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    intro i _
    simp [sampleValues]
  have proj1 (w : X × Y → ℝ≥0∞) :
      Measure.map Prod.fst (∑ z ∈ C, w z • Measure.dirac z) =
        ∑ z ∈ C, w z • Measure.dirac z.1 := by
    rw [Measure.map_finset_sum]
    · simp [Measure.map_smul, measurable_fst]
    · exact measurable_fst.aemeasurable
  have proj2 (w : X × Y → ℝ≥0∞) :
      Measure.map Prod.snd (∑ z ∈ C, w z • Measure.dirac z) =
        ∑ z ∈ C, w z • Measure.dirac z.2 := by
    rw [Measure.map_finset_sum]
    · simp [Measure.map_smul, measurable_snd]
    · exact measurable_snd.aemeasurable
  constructor
  · rintro ⟨hx, hy⟩
    have hX : ∀ᵐ z ∂γ, z.1 ∈ sampleValues x := by
      rw [← ae_map_iff measurable_fst.aemeasurable (by measurability), hx]
      exact sampleAE x
    have hY : ∀ᵐ z ∂γ, z.2 ∈ sampleValues y := by
      rw [← ae_map_iff measurable_snd.aemeasurable (by measurability), hy]
      exact sampleAE y
    have hC : ∀ᵐ z ∂γ, z ∈ C := by
      filter_upwards [hX, hY] with z h₁ h₂
      exact Finset.mem_product.mpr ⟨h₁, h₂⟩
    have hsum := Measure.ae_mem_finset_iff.mp hC
    refine ⟨(fun z => γ {z}), hsum, ?_, ?_⟩
    · rwa [← proj1, ← hsum]
    · rwa [← proj2, ← hsum]
  · rintro ⟨w, hw, hx, hy⟩
    rw [hw, proj1, proj2]
    exact ⟨hx, hy⟩
