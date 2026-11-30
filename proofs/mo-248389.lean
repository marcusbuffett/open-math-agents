import OMAStatements.S_mo_248389

open OMA.S_mo_248389
open scoped BigOperators

open MeasureTheory
open scoped ENNReal

private theorem borel_eq_of_singletons (m : MeasurableSpace ℝ) (hm : m ≤ borel ℝ)
    (hc : @MeasurableSpace.CountablyGenerated ℝ m)
    (hs : @MeasurableSingletonClass ℝ m) : m = borel ℝ := by
  have hsep : @MeasurableSpace.CountablySeparated ℝ m := by
    letI : MeasurableSpace ℝ := m
    letI := hc
    letI := hs
    infer_instance
  obtain ⟨a, ha, h_inj⟩ := @MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
    ℝ m hsep
  letI : MeasurableSpace ℝ := borel ℝ
  have hab : Measurable a := fun s h ↦ hm (a ⁻¹' s) (ha h)
  have he := hab.measurableEmbedding h_inj
  refine le_antisymm hm (fun s hs ↦ ?_)
  have h := ha (he.measurableSet_image' hs)
  simpa only [Set.preimage_image_eq _ h_inj] using h

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG hFc hGc hFs hGs f hf hmass
  letI : MeasurableSpace ℝ := borel ℝ
  refine ⟨borel_eq_of_singletons F hF hFc hFs, borel_eq_of_singletons G hG hGc hGs, ?_⟩
  have hfin : ∀ᵐ x ∂volume, f x < ∞ := ae_lt_top hf (by rw [hmass]; norm_num)
  rw [integrable_withDensity_iff_integrable_smul' hf hfin]
  simp only [smul_eq_mul, mul_neg]
  exact integrable_neg_iff
