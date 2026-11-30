import OMAStatements.S_mo_348715

open MeasureTheory Set Filter TopologicalSpace OMA.S_mo_348715
open scoped NNReal ENNReal BoundedContinuousFunction Topology InnerProductSpace

private theorem hilbertProjection {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : X → Y) (Q : Set X) (θ : X)
    (hQ : Q.Nonempty) (hQc : IsCompact Q) (hconv : Convex ℝ (F '' Q))
    (hcont : Continuous fun x => dist (F x) (F θ)) :
    ∃ p ∈ Q, ∀ μ ∈ Q, dist (F p) (F θ) ^ 2 + dist (F μ) (F p) ^ 2 ≤ dist (F μ) (F θ) ^ 2 := by
  obtain ⟨p, hp, hmin⟩ := hQc.exists_isMinOn hQ hcont.continuousOn
  have hFp : F p ∈ F '' Q := ⟨p, hp, rfl⟩
  have hopt : IsMinOn (fun q : Y => ‖F θ - q‖) (F '' Q) (F p) := by
    rintro _ ⟨μ, hμ, rfl⟩
    have h : dist (F μ) (F θ) ≥ dist (F p) (F θ) := hmin hμ
    change ‖F θ - F p‖ ≤ ‖F θ - F μ‖
    simpa only [dist_comm _ (F θ), dist_eq_norm] using h
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv hFp).mp (hopt.iInf_eq hFp).symm
  refine ⟨p, hp, fun μ hμ => ?_⟩
  have hs := hinner (F μ) ⟨μ, hμ, rfl⟩
  rw [dist_comm (F p) (F θ), dist_comm (F μ) (F θ)]
  simp only [dist_eq_norm]
  rw [show F θ - F μ = (F θ - F p) - (F μ - F p) by abel,
    norm_sub_sq_real (F θ - F p) (F μ - F p)]
  linarith

private theorem integralMixture {E : Type*} [MeasurableSpace E]
    (f : E → ℝ) (μ ν : ProbabilityMeasure E) (a b : ℝ≥0) (hab : a + b = 1)
    (hμ : Integrable f μ.toMeasure) (hν : Integrable f ν.toMeasure) :
    (∫ x, f x ∂(mixture a b hab μ ν).toMeasure) =
      (a : ℝ) * (∫ x, f x ∂μ.toMeasure) + (b : ℝ) * (∫ x, f x ∂ν.toMeasure) := by
  change (∫ x, f x ∂((a : ℝ≥0∞) • μ.toMeasure + (b : ℝ≥0∞) • ν.toMeasure)) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.coe_ne_top)
    (hν.smul_measure ENNReal.coe_ne_top), integral_smul_measure, integral_smul_measure]
  rfl

private theorem metricWithProjections {E Y : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : ProbabilityMeasure E → Y) (hF : Function.Injective F)
    (hd : Continuous fun p : ProbabilityMeasure E × ProbabilityMeasure E => dist (F p.1) (F p.2))
    (hconv : ∀ Q : Set (ProbabilityMeasure E), isConvex Q → Convex ℝ (F '' Q)) :
    ∃ metric : MetricSpace (ProbabilityMeasure E),
      let d := @dist (ProbabilityMeasure E) metric.toDist
      Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E => d p.1 p.2) ∧
      ∀ (Q : Set (ProbabilityMeasure E)) (θ : ProbabilityMeasure E),
        Q.Nonempty → IsCompact Q → isConvex Q →
        ∃ p ∈ Q, ∀ μ ∈ Q, d p θ ^ 2 + d μ p ^ 2 ≤ d μ θ ^ 2 := by
  refine ⟨MetricSpace.induced F hF inferInstance, hd, ?_⟩
  intro Q θ hQ hQc hv
  have hProd : Continuous (fun p : ProbabilityMeasure E => (p, θ)) :=
    continuous_id.prodMk continuous_const
  exact hilbertProjection F Q θ hQ hQc (hconv Q hv) (hd.comp hProd)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  classical
  intro E _ _ _ m _
  let B := countableBasis E
  let : Countable B := (countable_countableBasis E).to_subtype
  let C (s : Finset B) : Set E := (⋃ U ∈ s, (U : Set E))ᶜ
  have hC (s : Finset B) : IsClosed (C s) :=
    (isOpen_biUnion fun U _ => isOpen_of_mem_countableBasis U.property).isClosed_compl
  have hCu (s t : Finset B) : C (s ∪ t) = C s ∩ C t := by
    ext x
    simp [C]
    aesop
  have hπ : IsPiSystem (range C) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, hCu s t⟩
  have hm : m = MeasurableSpace.generateFrom (range C) := by
    rw [BorelSpace.measurable_eq (α := E), (isBasis_countableBasis E).borel_eq_generateFrom]
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro U hU
      have hc : C {⟨U, hU⟩} ∈ range C := mem_range_self _
      have hs := (MeasurableSpace.measurableSet_generateFrom hc).compl
      have he : C {⟨U, hU⟩} = Uᶜ := by
        ext x
        simp only [C, mem_compl_iff, mem_iUnion, Finset.mem_singleton]
        aesop
      simpa [he] using hs
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      rw [← (isBasis_countableBasis E).borel_eq_generateFrom, ← BorelSpace.measurable_eq (α := E)]
      exact (hC s).measurableSet
  let δ (n : ℕ) := (1 : ℝ) / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let J := Finset B × ℕ
  let : Encodable J := Encodable.ofCountable J
  let f (i : J) : E →ᵇ ℝ≥0 := thickenedIndicator (hδ i.2) (C i.1)
  let g (i : J) (μ : ProbabilityMeasure E) : ℝ := ∫ x, (f i x : ℝ) ∂μ.toMeasure
  have hg (i : J) : Continuous (g i) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (BoundedContinuousFunction.comp NNReal.toReal NNReal.isometry_coe.lipschitz (f i))
  have hgi (i : J) (μ : ProbabilityMeasure E) :
      Integrable (fun x => (f i x : ℝ)) μ.toMeasure :=
    integrable_thickenedIndicator (C i.1) (hδ i.2)
  have hgb (i : J) (μ : ProbabilityMeasure E) : g i μ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun _ => NNReal.coe_nonneg _, ?_⟩
    calc
      g i μ ≤ ∫ _ : E, (1 : ℝ) ∂μ.toMeasure :=
        integral_mono (hgi i μ) (integrable_const _) fun x => by
          exact_mod_cast thickenedIndicator_le_one (hδ i.2) (C i.1) x
      _ = 1 := by simp
  have hinj : Function.Injective (fun μ : ProbabilityMeasure E => fun i => g i μ) := by
    intro μ ν he
    apply Subtype.ext
    change μ.toMeasure = ν.toMeasure
    refine ext_of_generate_finite (range C) hm hπ ?_ (by simp)
    rintro _ ⟨s, rfl⟩
    have hμ := tendsto_integral_thickenedIndicator_of_isClosed μ.toMeasure (hC s) hδ
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hν := tendsto_integral_thickenedIndicator_of_isClosed ν.toMeasure (hC s) hδ
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq (n : ℕ) : g (s, n) μ = g (s, n) ν := congrFun he (s, n)
    change Tendsto (fun n => g (s, n) μ) _ _ at hμ
    change Tendsto (fun n => g (s, n) ν) _ _ at hν
    simp_rw [heq] at hμ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique hμ hν)
  let w (i : J) : ℝ := ((1 : ℝ) / 2) ^ Encodable.encode i
  have hw (i : J) : 0 < w i := by dsimp [w]; positivity
  have hws : Summable w := by simpa [w, one_div] using (summable_geometric_two_encode (ι := J))
  have hw1 (i : J) : w i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let F (μ : ProbabilityMeasure E) : lp (fun _ : J => ℝ) 2 :=
    ⟨fun i => w i * g i μ, memℓp_gen (hws.of_nonneg_of_le (fun _ => by positivity) (fun i => by
        have hr : ‖w i * g i μ‖ ^ (2 : ℝ≥0∞).toReal = (w i * g i μ) ^ 2 := by
          rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [hr]
        have hm := hgb i μ
        have hh : 0 ≤ w i * g i μ := mul_nonneg (hw i).le hm.1
        have hh' : w i * g i μ ≤ w i :=
          mul_le_of_le_one_right (hw i).le hm.2
        exact (pow_le_pow_left₀ hh hh' 2).trans (by nlinarith [(hw i).le, hw1 i])))⟩
  have hF : Function.Injective F := by
    intro μ ν h
    apply hinj
    funext i
    exact mul_left_cancel₀ (hw i).ne' (congrArg (fun z : lp (fun _ : J => ℝ) 2 => z i) h)
  let d (μ ν : ProbabilityMeasure E) := dist (F μ) (F ν)
  have hd : Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E => d p.1 p.2) := by
    have hform (μ ν : ProbabilityMeasure E) : d μ ν =
        Real.sqrt (∑' i, (w i * (g i μ - g i ν)) ^ 2) := by
      rw [show d μ ν = ‖F μ - F ν‖ from dist_eq_norm _ _,
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
      norm_num
      congr 1
      apply tsum_congr
      intro i
      change (w i * g i μ - w i * g i ν) ^ 2 = _
      ring
    simp_rw [hform]
    apply Real.continuous_sqrt.comp
    apply continuous_tsum (f := fun i (p : ProbabilityMeasure E × ProbabilityMeasure E) => (w i * (g i p.1 - g i p.2)) ^ 2) (fun i => (continuous_const.mul
      (((hg i).comp continuous_fst).sub ((hg i).comp continuous_snd))).pow 2) hws
    intro i p
    have h₁ := hgb i p.1
    have h₂ := hgb i p.2
    have hgabs : |g i p.1 - g i p.2| ≤ 1 := abs_le.mpr ⟨by linarith [h₁.1, h₂.2],
      by linarith [h₁.2, h₂.1]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w i * (g i p.1 - g i p.2))), ← sq_abs, abs_mul,
      abs_of_nonneg (hw i).le]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (hw i).le hgabs) 2).trans (by nlinarith [(hw i).le, hw1 i])
  have hconv (Q : Set (ProbabilityMeasure E)) (hv : isConvex Q) : Convex ℝ (F '' Q) := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    refine ⟨mixture a' b' hab' μ ν, hv hμ hν a' b' hab', ?_⟩
    apply Subtype.ext
    funext i
    change w i * g i (mixture a' b' hab' μ ν) = a * (w i * g i μ) + b * (w i * g i ν)
    have hsum : g i (mixture a' b' hab' μ ν) = a * g i μ + b * g i ν :=
      integralMixture _ μ ν a' b' hab' (hgi i μ) (hgi i ν)
    rw [hsum]
    ring
  exact @metricWithProjections E (lp (fun _ : J => ℝ) 2) _ _ _ _ _ F hF hd hconv
