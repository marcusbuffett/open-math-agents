import OMAStatements.S_mo_154874

open OMA.S_mo_154874
open scoped BigOperators

open Filter MeasureTheory Topology
open scoped Topology BoundedContinuousFunction NNReal

private theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  positivity

private theorem measurable_weight : Measurable weight := by
  unfold weight
  fun_prop

private noncomputable def weighted (μ : P₁) : FiniteMeasure ℝ :=
  ⟨(μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x)),
    isFiniteMeasure_withDensity (by
      have h : Integrable weight (μ.val : Measure ℝ) := (integrable_const (1 : ℝ)).add μ.property
      have hl := h.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm,
        lintegral_enorm_of_ae_nonneg (Eventually.of_forall fun x => (weight_pos x).le)] at hl
      exact hl.ne)⟩

private theorem weighted_ne_zero (μ : P₁) : weighted μ ≠ 0 := by
  intro h
  have h' : (μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x)) = 0 :=
    congrArg FiniteMeasure.toMeasure h
  have h₁ := withDensity_inv_same₀ (μ := (μ.val : Measure ℝ))
    measurable_weight.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (weight_pos x)).ne')
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [h', withDensity_zero_left] at h₁
  exact (IsProbabilityMeasure.ne_zero (μ := (μ.val : Measure ℝ))) h₁.symm

private theorem integral_weighted (g : ℝ →ᵇ ℝ) (μ : P₁) :
    (∫ x, g x ∂(weighted μ : Measure ℝ)) = test g μ := by
  change (∫ x, g x ∂(μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul measurable_weight.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [test, ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul]

private noncomputable def coordinates (μ : P₁) : ProbabilityMeasure ℝ × ℝ≥0 :=
  ((weighted μ).normalize, (weighted μ).mass)

private theorem tendsto_tests {ι : Type*} (l : Filter ι) (μs : ι → P₁) (μ : P₁) :
    Tendsto μs l (@nhds _ momentTopology μ) ↔
      ∀ g : ℝ →ᵇ ℝ, Tendsto (fun i => test g (μs i)) l (𝓝 (test g μ)) := by
  unfold momentTopology
  rw [nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_154874.main := by
  have ht : momentTopology = TopologicalSpace.induced coordinates inferInstance := by
    symm
    apply TopologicalSpace.ext_nhds
    intro μ
    rw [nhds_induced]
    apply le_antisymm
    · have h : Tendsto (fun x : P₁ => x) (comap coordinates (𝓝 (coordinates μ)))
          (@nhds _ momentTopology μ) := by
        rw [tendsto_tests]
        simp_rw [← integral_weighted]
        rw [← FiniteMeasure.tendsto_iff_forall_integral_tendsto]
        apply (FiniteMeasure.tendsto_normalize_iff_tendsto (weighted_ne_zero μ)).1
        exact (Prod.tendsto_iff _ _).1 (tendsto_comap : Tendsto coordinates
          (comap coordinates (𝓝 (coordinates μ))) (𝓝 (coordinates μ)))
      exact tendsto_id'.mp h
    · have h : Tendsto (fun x : P₁ => x) (@nhds _ momentTopology μ)
          (comap coordinates (𝓝 (coordinates μ))) := by
        rw [tendsto_comap_iff]
        apply (Prod.tendsto_iff _ _).2
        apply (FiniteMeasure.tendsto_normalize_iff_tendsto (weighted_ne_zero μ)).2
        rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
        simp_rw [integral_weighted]
        exact (tendsto_tests _ _ _).1 tendsto_id
      exact tendsto_id'.mp h
  refine ⟨?_, fun μs μ => tendsto_tests _ μs μ⟩
  rw [ht]
  exact TopologicalSpace.firstCountableTopology_induced P₁ _ coordinates
