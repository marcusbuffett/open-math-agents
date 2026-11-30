import OMAStatements.S_mo_87098

open OMA.S_mo_87098 MeasureTheory Set Filter ContinuousMap
open scoped Topology ENNReal OMA.S_mo_87098

private theorem limitLaw_prob : IsProbabilityMeasure limitLaw := by
  let f (x : ℝ) := Real.exp (-2 * |x|)
  have hInt : (∫ x, f x) = 1 := by
    change (∫ x : ℝ, Real.exp (-2 * |x|)) = 1
    rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-2 * x))]
    have h := integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := (2 : ℝ))
      (by positivity) (by positivity)
    norm_num [Real.rpow_neg_one, Real.Gamma_two] at h
    rw [show (∫ x : ℝ in Ioi 0, Real.exp (-2 * x)) =
        ∫ x : ℝ in Ioi 0, Real.exp (-(2 * x)) by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      congr 1
      ring, h]
    norm_num
  have hInteg : Integrable f := by
    by_contra h
    rw [integral_undef h] at hInt
    norm_num at hInt
  constructor
  rw [limitLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (f x)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hInteg (ae_of_all _ fun _ => (Real.exp_pos _).le), hInt]
  simp

private theorem limitLaw_pos : 0 < limitLaw (Ici 1) := by
  apply bot_lt_iff_ne_bot.mpr
  unfold limitLaw
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-2 * |x|))) := by fun_prop
  have hs : {x : ℝ | ENNReal.ofReal (Real.exp (-2 * |x|)) ≠ 0} = univ := by
    ext x
    simp [Real.exp_pos]
  change _ ≠ (0 : ℝ≥0∞)
  rw [ne_eq, withDensity_apply_eq_zero hm, hs, univ_inter]
  have hvol : (0 : ℝ≥0∞) < volume (Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]
    norm_num
  exact ne_of_gt (hvol.trans_le (measure_mono Icc_subset_Ici_self))

private theorem no_decay (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hμ : HasLimitMarginals μ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    ¬ ∀ᵐ p ∂μ, ∀ᶠ n in atTop, p (t n) < 1 := by
  intro h
  let A (n : ℕ) : Set C(ℝ, ℝ) := (fun p : C(ℝ, ℝ) => p (t n)) ⁻¹' Ici 1
  let S (N : ℕ) : Set C(ℝ, ℝ) := ⋃ n : ℕ, ⋃ (_ : N ≤ n), A n
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_Ici.preimage (continuous_eval_const (t n)).measurable
  have hAnt : Antitone S := fun i j hij => iUnion_mono fun n =>
    iUnion_mono' fun hn => ⟨hij.trans hn, subset_rfl⟩
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j
  have hzero : μ (⋂ n, S n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with p hp
    obtain ⟨N, hN⟩ := eventually_atTop.mp hp
    intro hAll
    obtain ⟨n, hn, hAn⟩ := mem_iUnion₂.mp (mem_iInter.mp hAll N)
    exact (not_le_of_gt (hN n hn)) hAn
  have hA (n : ℕ) : μ (A n) = limitLaw (Ici 1) := by
    rw [← hμ (t n) (ht n), Measure.map_apply (continuous_eval_const _).measurable measurableSet_Ici]
  have hLower : limitLaw (Ici 1) ≤ μ (⋂ n, S n) := by
    rw [hAnt.measure_iInter (fun n => (hSm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    rw [← hA n]
    exact measure_mono fun _ hp => mem_iUnion₂.mpr ⟨n, le_rfl, hp⟩
  exact (not_le_of_gt limitLaw_pos) (hzero ▸ hLower)

theorem OMA.solution : type_of% @OMA.S_mo_87098.main := by
  constructor
  · let := limitLaw_prob
    have hc : Continuous (ContinuousMap.const ℝ : ℝ → C(ℝ, ℝ)) :=
      continuous_of_continuous_uncurry _ continuous_fst
    refine ⟨Measure.map (ContinuousMap.const ℝ) limitLaw,
      Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_⟩
    intro t _
    rw [Measure.map_map (continuous_eval_const t).measurable hc.measurable]
    exact Measure.map_id
  · intro μ hProb hμ
    let := hProb
    constructor
    · intro h
      apply no_decay μ hμ (fun n : ℕ => (n : ℝ) + 1) (fun _ => by positivity)
      filter_upwards [h] with p hp
      obtain ⟨B, hB⟩ := hp.bddAbove
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_gt_atTop B)] with n hn
      have hz : p ((n : ℝ) + 1) = 0 := by
        by_contra hne
        exact (not_le_of_gt hn) (hB (subset_tsupport _ hne))
      simp [hz]
    · intro W hW hAC
      apply no_decay μ hμ (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => by positivity)
      filter_upwards [hAC.ae_le hW] with p hp
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hc := p.continuous.tendsto 0 |>.comp ht
      rw [hp] at hc
      exact hc.eventually (gt_mem_nhds zero_lt_one)
