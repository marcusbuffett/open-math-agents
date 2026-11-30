import OMAStatements.S_mo_457008

open OMA.S_mo_457008 MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

private noncomputable def γ := gaussianReal 0 2

local instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

local instance : IsProbabilityMeasure noise := by unfold noise; infer_instance

private theorem γ_mass_pos : 0 < γ (Ici 1) := by
  by_contra! h
  have hz : γ (Ici 1) = 0 := le_antisymm h zero_le
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num) hz
  have hpos : (0 : ℝ≥0∞) < volume (Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]
    norm_num
  exact (not_le_of_gt hpos) (hv ▸ measure_mono Icc_subset_Ici_self)

private theorem ae_not_l2 : ∀ᵐ x ∂noise, ¬ Memℓp x 2 := by
  let A (n : ℕ) : Set (ℕ → ℝ) := Function.eval n ⁻¹' Ici 1
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_Ici.preimage (measurable_pi_apply n)
  have hA (n : ℕ) : noise (A n) = γ (Ici 1) := by
    have hm : noise.map (Function.eval n) = γ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => γ) n).map_eq
    rw [← hm, Measure.map_apply (measurable_pi_apply n) measurableSet_Ici]
  have hInd : iIndepSet A noise := by
    apply (iIndepSet_iff_meas_biInter hAm).mpr
    intro s
    have heq : (⋂ n ∈ s, A n) = (s : Set ℕ).pi (fun _ => Ici (1 : ℝ)) := by
      ext x
      simp [A, Set.mem_pi]
    rw [heq]
    unfold noise
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici)]
    change (∏ _ ∈ s, γ (Ici 1)) = ∏ n ∈ s, noise (A n)
    simp [hA]
  have hMany : noise (limsup A atTop) = 1 := by
    apply measure_limsup_eq_one hAm hInd
    simp only [hA]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt γ_mass_pos)
  have hAE : ∀ᵐ x ∂noise, x ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (by
      rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter]
      simp_rw [iSup_eq_iUnion]
      exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun _ => hAm n)).2 hMany
  filter_upwards [hAE] with x hx hl2
  have hs : Summable (fun i => (x i) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs, Real.rpow_natCast] using
      hl2.summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have hev : ∀ᶠ n in atTop, x n ^ 2 < 1 :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  have hev' : ∀ᶠ n in atTop, x ∉ A n := by
    filter_upwards [hev] with n hn
    intro hxn
    change 1 ≤ x n at hxn
    nlinarith
  exact (mem_limsup_iff_frequently_mem.mp hx) hev'

private noncomputable def clip (x : ℝ) : ℝ := min |x| 1

private theorem clip_nonneg (x : ℝ) : 0 ≤ clip x :=
  le_min (abs_nonneg x) zero_le_one

private theorem clip_int {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => clip (f x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (hf.abs.min measurable_const).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _)]
      exact min_le_right _ _

private theorem clip_expectation_pos : 0 < ∫ x, clip x ∂γ := by
  rw [integral_pos_iff_support_of_nonneg clip_nonneg (clip_int measurable_id)]
  refine γ_mass_pos.trans_le (measure_mono ?_)
  intro x hx
  have h1 : 1 ≤ |x| := hx.trans (le_abs_self x)
  change clip x ≠ 0
  simp [clip, min_eq_right h1]

private theorem projected_zero (N : ℕ) (x : ℕ → ℝ) : projectFourier N x 0 = x 0 := by
  classical
  simp only [projectFourier, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem OMA.solution : type_of% @OMA.S_mo_457008.main := by
  let v : FourierL2 := lp.single 2 0 1
  let F (x : FourierL2) := clip (x 0) • v
  have hnv : ‖v‖ = 1 := by simp [v, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
  have hproj (N : ℕ) (x : ℕ → ℝ) : F (projectFourier N x) = clip (x 0) • v := by
    simp [F, projected_zero]
  refine ⟨F, ?_, ?_, ?_, ∫ x, clip x ∂γ, clip_expectation_pos, ?_⟩
  · intro x
    rw [show F x = clip (x 0) • v from rfl, norm_smul, hnv, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _)]
    have h₀ := lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) x 0
    exact (min_le_left _ _).trans (by simpa using h₀)
  · intro N
    simp_rw [hproj]
    exact (clip_int (measurable_pi_apply 0)).smul_const v
  · have hzero : extendByZero F =ᵐ[noise] (fun _ => 0) := by
      filter_upwards [ae_not_l2] with x hx
      simp [extendByZero, hx]
    simpa using integral_congr_ae hzero
  · intro N
    simp_rw [hproj]
    rw [integral_smul_const]
    have hm : noise.map (Function.eval 0) = γ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => γ) 0).map_eq
    have hEval : (∫ x, clip (x 0) ∂noise) = ∫ x, clip x ∂γ := by
      rw [← hm, integral_map (measurable_pi_apply 0).aemeasurable]
      exact (measurable_id.abs.min measurable_const).aestronglyMeasurable
    rw [hEval]
    simp [v, lp.coeFn_smul]
