import OMAStatements.S_mo_269533

open MeasureTheory Filter Topology Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_269533.main := by
  intro X _ _ _ _ W μs μ _ hμs hcompact f C hfm hfs hC
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have hem : IsEmbedding (fun (x : W) (l : StrongDual ℝ X) => l x) :=
    WeakBilin.isEmbedding (separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℝ X))
  let : T2Space W := hem.t2Space
  let : RegularSpace W := hem.regularSpace
  let : LindelofSpace W := LindelofSpace.of_continuous_surjective (toWeakSpaceCLM ℝ X).continuous
    toWeakSpaceCLM_bijective.surjective
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC (toWeakSpace ℝ X 0))
  have hfi (ρ : ProbabilityMeasure W) : Integrable f (ρ : Measure W) :=
    Integrable.of_bound hfm.aestronglyMeasurable C (Eventually.of_forall hC)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (8 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hmet, hmass⟩ := hcompact δ hδ
  have hKc := hK.isClosed
  have hm' : (μ : Measure W) Kᶜ ≤ ENNReal.ofReal δ := by
    by_contra! h
    obtain ⟨L, hLsub, hL, hLmass⟩ := hKc.measurableSet.compl.exists_lt_isCompact h
    obtain ⟨g, hg0, hg1, hgb⟩ := exists_continuous_zero_one_of_isClosed hKc hL.isClosed
      (disjoint_compl_right.mono_right hLsub)
    let G : BoundedContinuousFunction W ℝ := BoundedContinuousFunction.mkOfBound g 1 (by
      intro x y
      change dist (g x) (g y) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hgb x).1, (hgb x).2, (hgb y).1, (hgb y).2])
    have gi (ρ : ProbabilityMeasure W) : Integrable g (ρ : Measure W) :=
      Integrable.of_bound g.continuous.measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgb x).1]
          exact (hgb x).2)
    have hupper (n : ℕ) : (∫ x, g x ∂(μs n : Measure W)) ≤ δ := by
      have h := integral_mono (gi (μs n)) ((integrable_const (1 : ℝ)).indicator hKc.measurableSet.compl)
        (fun x => by
          by_cases hx : x ∈ K
          · simp [hg0 hx, hx]
          · simpa [hx] using (hgb x).2)
      rw [integral_indicator_const 1 hKc.measurableSet.compl, smul_eq_mul, mul_one] at h
      exact h.trans (by
        change ((↑(μs n) : Measure W) Kᶜ).toReal ≤ δ
        simpa [hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass n))
    have hconv := hμs G
    have hu : (∫ x, g x ∂(μ : Measure W)) ≤ δ :=
      le_of_tendsto hconv (Eventually.of_forall hupper)
    have hlo := integral_mono ((integrable_const (1 : ℝ)).indicator hL.isClosed.measurableSet)
      (gi μ) (fun x => by
        by_cases hx : x ∈ L
        · simp [hg1 hx, hx]
        · simpa [hx] using (hgb x).1)
    rw [integral_indicator_const 1 hL.isClosed.measurableSet, smul_eq_mul, mul_one] at hlo
    have hlower : δ < (μ : Measure W).real L := by
      change δ < ((μ : Measure W) L).toReal
      simpa [hδ.le] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        (measure_ne_top (μ : Measure W) L)).mpr hLmass
    exact (not_le_of_gt hlower) (hlo.trans hu)
  let : TopologicalSpace.MetrizableSpace K := hmet
  have hfc : Continuous (fun x : K => f x) :=
    SeqContinuous.continuous (fun _ x hu => hfs ((continuous_subtype_val.tendsto x).comp hu))
  let v : BoundedContinuousFunction K ℝ := BoundedContinuousFunction.mkOfBound ⟨_, hfc⟩ (2 * C) (by
    intro x y
    change dist (f x) (f y) ≤ _
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hC x, hC y]))
  obtain ⟨g, hgn, hgv⟩ := v.exists_extension_norm_eq_of_isClosedEmbedding
    hKc.isClosedEmbedding_subtypeVal
  have hv : ‖v‖ ≤ C := (BoundedContinuousFunction.norm_le hC₀).mpr fun x => hC x
  have hg (x : W) : ‖g x‖ ≤ C := (g.norm_coe_le_norm x).trans (hgn.symm ▸ hv)
  have hdiff (ρ : ProbabilityMeasure W) (hm : (ρ : Measure W) Kᶜ ≤ ENNReal.ofReal δ) :
      |(∫ x, f x ∂(ρ : Measure W)) - ∫ x, g x ∂(ρ : Measure W)| ≤ 2 * C * δ := by
    let ν : Measure W := ↑ρ
    have hgi : Integrable g ν := Integrable.of_bound g.continuous.measurable.aestronglyMeasurable C
      (Eventually.of_forall hg)
    rw [← integral_sub (hfi ρ) hgi]
    have hzero : (∫ x in K, f x - g x ∂ν) = 0 := by
      rw [setIntegral_congr_fun hKc.measurableSet (g := fun _ => 0), integral_zero]
      intro x hx
      have h := congrFun hgv ⟨x,hx⟩
      exact sub_eq_zero.mpr h.symm
    have he := setIntegral_compl hKc.measurableSet ((hfi ρ).sub hgi)
    change (∫ x in Kᶜ, f x - g x ∂ν) = (∫ x, f x - g x ∂ν) -
      ∫ x in K, f x - g x ∂ν at he
    rw [hzero, sub_zero] at he
    rw [← he, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 2 * C) (measure_lt_top ν _) (fun x _ => ?_)).trans ?_
    · exact (norm_sub_le _ _).trans (by linarith [hC x, hg x])
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (ν Kᶜ).toReal ≤ δ
      simpa only [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hconv := hμs g
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have ha := hdiff (μs n) (hmass n)
  have hb := hdiff μ hm'
  have hc := hN n hn
  rw [Real.dist_eq] at hc ⊢
  have hsmall : 4 * C * δ ≤ ε / 2 := by
    dsimp [δ]
    have hden : 0 < 8 * (C + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  apply abs_lt.mpr
  constructor
  · linarith [(abs_le.mp ha).1, (abs_le.mp hb).2, (abs_lt.mp hc).1]
  · linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_lt.mp hc).2]
