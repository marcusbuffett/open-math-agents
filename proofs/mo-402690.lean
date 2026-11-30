import OMAStatements.S_mo_402690

open OMA.S_mo_402690 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

private theorem cantorNull : volume cantorSet = 0 := by
  have hsmall (s : Set ℝ) : volume ((fun x : ℝ => x / 3) '' s) = (1 / 3 : ℝ≥0∞) * volume s := by
    have he : ((fun x : ℝ => x / 3) '' s) = (fun x : ℝ => 3 * x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        change 3 * (a / 3) ∈ s
        rwa [show 3 * (a / 3) = a by ring]
      · intro hx
        exact ⟨3 * x, hx, by ring⟩
    rw [he, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    have h : ENNReal.ofReal (1 / (3 : ℝ)) = 1 / (3 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    simpa [one_div] using h
  have hshift (s : Set ℝ) :
      ((fun x : ℝ => (2 + x) / 3) '' s) =
        (fun x : ℝ => x + -(2 / 3 : ℝ)) ⁻¹' ((fun x : ℝ => x / 3) '' s) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, by ring⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, by linarith⟩
  have hstage (n : ℕ) : volume (preCantorSet n) ≤ (2 / 3 : ℝ≥0∞) ^ n := by
    induction n with
    | zero => simp [Real.volume_Icc]
    | succ n ih =>
      rw [preCantorSet_succ]
      calc
        _ ≤ volume ((fun x : ℝ => x / 3) '' preCantorSet n) +
            volume ((fun x : ℝ => (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
        _ = (2 / 3 : ℝ≥0∞) * volume (preCantorSet n) := by
          rw [hshift, measure_preimage_add_right, hsmall, ← add_mul]
          congr 1
          rw [← two_mul]
          simp [div_eq_mul_inv]
        _ ≤ _ := by rw [pow_succ']; gcongr
  apply le_antisymm _ bot_le
  have hpow : Tendsto (fun n : ℕ => (2 / 3 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      norm_num)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hpow ?_
  intro n
  exact (measure_mono (Set.iInter_subset _ n)).trans (hstage n)

private theorem supportedCantorMeasure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ cantorSet = 1 ∧
      (∀ x : ℝ, μ {x} = 0) := by
  let coin : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let _ : IsProbabilityMeasure coin := ⟨by
    simp only [coin, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one, smul_eq_mul]
    rw [← two_mul, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    ⟩
  let ν : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)
  let e (b : ℕ → Bool) : ℝ := cantorSetHomeomorphNatToBool.symm b
  have he : Measurable e :=
    (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable
  have hν : IsProbabilityMeasure ν := inferInstance
  have hsingleton (b : ℕ → Bool) : ν {b} = 0 := by
    have hcoin (x : Bool) : coin {x} = (1 / 2 : ℝ≥0∞) := by
      cases x <;> simp [coin]
    rw [show ν = _ from rfl, Measure.infinitePi_singleton]
    simp only [hcoin]
    rw [ENNReal.tprod_eq_iInf_prod (fun _ => by norm_num)]
    apply le_antisymm _ bot_le
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hpow ?_
    intro n
    calc
      _ ≤ ∏ _ ∈ Finset.range n, (1 / 2 : ℝ≥0∞) := iInf_le _ (Finset.range n)
      _ = _ := by simp
  refine ⟨ν.map e, Measure.isProbabilityMeasure_map he.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply he isClosed_cantorSet.measurableSet]
    have hall : e ⁻¹' cantorSet = Set.univ := Set.eq_univ_of_forall fun b =>
      (cantorSetHomeomorphNatToBool.symm b).property
    rw [hall, measure_univ]
  · intro x
    rw [Measure.map_apply he (measurableSet_singleton _)]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hx
      have hInjective : Function.Injective e :=
        Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective
      have heq : e ⁻¹' {e b} = {b} := by ext a; simp [hInjective.eq_iff]
      rw [heq, hsingleton]
    · have heq : e ⁻¹' {x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact hx ⟨b, hb⟩
      rw [heq, measure_empty]

theorem OMA.solution : type_of% @OMA.S_mo_402690.main := by
  classical
  obtain ⟨μ, hμ, hCantor, hSingle⟩ := supportedCantorMeasure
  let X := cdf μ
  let f : ℝ → ℝ := cantorSet.indicator (fun _ => 1)
  have hmeasure : X.measure = μ := measure_cdf μ
  have hzeroCompl : μ cantorSetᶜ = 0 := by
    rw [measure_compl isClosed_cantorSet.measurableSet (measure_ne_top _ _), hCantor,
      measure_univ, tsub_self]
  have hcont : Continuous X := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (X.mono.continuousAt_iff_leftLim_eq_rightLim).mpr
    rw [X.rightLim_eq]
    apply le_antisymm (X.mono.leftLim_le le_rfl)
    have he : ENNReal.ofReal (X t - Function.leftLim X t) = 0 := by
      rw [← X.measure_singleton, hmeasure, hSingle]
    exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp he)
  have hstart : X 0 = 0 := by
    apply (ENNReal.ofReal_eq_zero.mp ?_).antisymm (cdf_nonneg μ 0)
    rw [ofReal_cdf]
    have hsub : Set.Iic (0 : ℝ) ⊆ cantorSetᶜ ∪ {0} := by
      intro t ht
      by_cases he : t ∈ cantorSet
      · exact Or.inr (le_antisymm ht (cantorSet_subset_unitInterval he).1)
      · exact Or.inl he
    apply measure_mono_null hsub
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hzeroCompl, hSingle])) bot_le
  have hnull : (∫⁻ t in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (f t)) ^ 2) = 0 := by
    apply lintegral_congr_ae _ |>.trans (lintegral_zero)
    have hAE : ∀ᵐ t : ℝ ∂volume, t ∉ cantorSet := by
      rw [ae_iff]
      simpa using cantorNull
    filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le hAE] with t ht
    simp [f, Set.indicator_of_notMem ht]
  have hone : (∫ t in Set.Ioc (0 : ℝ) 1, f t ∂X.measure) = 1 := by
    rw [hmeasure]
    have he : μ (Set.Ioc (0 : ℝ) 1 ∩ cantorSet) = 1 := by
      have hsub : cantorSet ⊆ (Set.Ioc (0 : ℝ) 1 ∩ cantorSet) ∪ {0} := by
        intro t ht
        have ht' := cantorSet_subset_unitInterval ht
        rcases eq_or_lt_of_le ht'.1 with h | h
        · exact Or.inr h.symm
        · exact Or.inl ⟨⟨h, ht'.2⟩, ht⟩
      apply le_antisymm
      · simpa [hCantor] using measure_mono (μ := μ) (Set.inter_subset_right :
          Set.Ioc (0 : ℝ) 1 ∩ cantorSet ⊆ cantorSet)
      · exact hCantor ▸ (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
          (by rw [hSingle, add_zero]))
    change (∫ t in Set.Ioc (0 : ℝ) 1, cantorSet.indicator (fun _ => (1 : ℝ)) t ∂μ) = 1
    rw [integral_indicator isClosed_cantorSet.measurableSet, Measure.restrict_restrict
      isClosed_cantorSet.measurableSet, integral_const, measureReal_def, Set.inter_comm, Measure.restrict_apply_univ, he]
    simp
  refine ⟨X, f, hcont, hstart, measurable_const.indicator isClosed_cantorSet.measurableSet,
    fun t => ?_, hnull, hone, ?_⟩
  · by_cases h : t ∈ cantorSet <;> simp [f, h]
  · intro Ω _ P _ B _ Y hY hI ε hε
    rw [hnull] at hI
    have hA := (lintegral_eq_zero_iff' (hY.abs.ennreal_ofReal.pow_const 2)).mp hI
    have hz : Y =ᵐ[P] 0 := by
      filter_upwards [hA] with ω hω
      change (ENNReal.ofReal |Y ω|) ^ 2 = 0 at hω
      simpa using hω
    let _ := cond_isProbabilityMeasure hε
    have hz' := (cond_absolutelyContinuous (μ := P) (s := tube B X ε)).ae_le hz
    rw [Measure.map_congr hz']
    change Measure.map (fun _ : Ω => (0 : ℝ)) _ = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
