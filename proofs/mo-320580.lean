import OMAStatements.S_mo_320580
import Mathlib

open MeasureTheory Filter OMA.S_mo_320580
open scoped NNReal ENNReal Topology ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_320580.main := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t => if 1 ≤ t then inferInstance else ⊥
      mono' := by
        intro s t hst
        by_cases hs : 1 ≤ s
        · simp [hs, hs.trans hst]
        · simp [hs]
      le' := by intro t; split_ifs <;> simp }
  let X (ω : Bool) : ℝ := if ω then 3 else -3
  let M (t : ℝ≥0) (ω : Bool) := if 1 ≤ t then X ω else 0
  let L (t : ℝ≥0) (ω : Bool) := if 1 < t then X ω else 0
  let A (t : ℝ≥0) (_ : Bool) : ℝ := if 1 ≤ t then 3 else 0
  have hmX : Measurable X := measurable_of_countable _
  have hi (b : Bool) : Integrable X (Measure.dirac b) :=
    integrable_dirac (by simp)
  have hiX : Integrable X μ :=
    ((hi true).smul_measure (by norm_num)).add_measure ((hi false).smul_measure (by norm_num))
  have hmean : ∫ ω, X ω ∂μ = 0 := by
    unfold μ
    rw [integral_add_measure ((hi true).smul_measure (by norm_num))
      ((hi false).smul_measure (by norm_num))]
    simp [integral_smul_measure, X]
  have hM : Martingale M F μ := by
    constructor
    · intro t
      by_cases ht : 1 ≤ t
      · rw [show F t = Bool.instMeasurableSpace from if_pos ht]
        simpa [M, ht] using hmX.stronglyMeasurable
      · simpa [M, ht] using (stronglyMeasurable_const (b := (0 : ℝ)))
    · intro s t hst
      by_cases hs : 1 ≤ s
      · have ht := hs.trans hst
        have hce := condExp_of_stronglyMeasurable (μ := μ)
          (le_rfl : Bool.instMeasurableSpace ≤ Bool.instMeasurableSpace) hmX.stronglyMeasurable hiX
        rw [show F s = Bool.instMeasurableSpace from if_pos hs]
        simp [M, hs, ht, hce]
      · rw [show F s = ⊥ from if_neg hs, condExp_bot]
        by_cases ht : 1 ≤ t <;> simp [M, hs, ht, hmean]
  have hr t ω : Tendsto (fun s => M s ω) (𝓝[Set.Ici t] t) (𝓝 (M t ω)) := by
    apply tendsto_const_nhds.congr'
    by_cases ht : 1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [M, ht, ht.trans (show t ≤ s from hs)]
    · have hh : Set.Iio (1 : ℝ≥0) ∈ 𝓝[Set.Ici t] t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ht))
      filter_upwards [hh] with s hs
      simp [M, ht, not_le_of_gt (show s < 1 from hs)]
  have hl t ω : Tendsto (fun s => M s ω) (𝓝[Set.Iio t] t) (𝓝 (L t ω)) := by
    apply tendsto_const_nhds.congr'
    by_cases ht : 1 < t
    · have hh : Set.Ioi (1 : ℝ≥0) ∈ 𝓝[Set.Iio t] t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
      filter_upwards [hh] with s hs
      simp [M, L, ht, (show 1 < s from hs).le]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [M, L, ht, not_le_of_gt ((show s < t from hs).trans_le (le_of_not_gt ht))]
  have hpred : IsStronglyPredictable F A := by
    have hset : MeasurableSet[F.predictable] (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool)) := by
      let Q := {q : ℚ // 0 ≤ q ∧ q < 1}
      have he : Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool) =
          ⋂ q : Q, Set.Ioi (Real.toNNReal (q.val : ℝ)) ×ˢ (Set.univ : Set Bool) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
        refine ⟨fun ht q => lt_of_lt_of_le ?_ ht, fun hh => le_of_not_gt fun ht => ?_⟩
        · change ((Real.toNNReal (q.val : ℝ) : ℝ≥0) : ℝ) < 1
          rw [Real.coe_toNNReal _ (by exact_mod_cast q.property.1)]
          exact_mod_cast q.property.2
        · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (t : ℝ) < 1 from ht)
          have hq₀ : 0 ≤ (q : ℝ) := t.property.trans hq₁.le
          have bad := hh ⟨q, by exact_mod_cast hq₀, by exact_mod_cast hq₂⟩
          change ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) < t at bad
          rw [Real.coe_toNNReal _ hq₀] at bad
          exact (not_lt_of_ge hq₁.le) bad
      rw [he]
      exact MeasurableSet.iInter fun _ => measurableSet_predictable_Ioi_prod MeasurableSet.univ
    let : MeasurableSpace (ℝ≥0 × Bool) := F.predictable
    have he : (Set.Ici (1 : ℝ≥0) ×ˢ (Set.univ : Set Bool)).piecewise
        (fun _ => (3 : ℝ)) (fun _ => 0) = fun p => A p.1 p.2 := by
      funext p
      simp [Set.piecewise, A]
    change StronglyMeasurable[F.predictable] (fun p : ℝ≥0 × Bool => A p.1 p.2)
    rw [← he]
    exact ((measurable_const (a := (3 : ℝ))).piecewise hset
      (measurable_const (a := (0 : ℝ)))).stronglyMeasurable
  have ha : largeVariation M L 1 = A := by
    ext t ω
    unfold largeVariation
    rw [tsum_eq_single 1]
    · cases ω <;> simp [M, L, A, X]
    · intro s hs
      rcases lt_or_gt_of_ne hs with h | h
      · simp [M, L, not_le_of_gt h, not_lt_of_ge h.le]
      · simp [M, L, h, h.le]
  refine ⟨μ, hμ, F, M, L, A, hM, hr, hl, hpred, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨by norm_num [A], fun s t hst => ?_⟩
    by_cases hs : 1 ≤ s
    · simp [A, hs, hs.trans hst]
    · by_cases ht : 1 ≤ t <;> norm_num [A, hs, ht]
  · rw [ha, sub_self]
    exact martingale_zero ℝ F μ
  · rw [ha]
    exact Filter.Eventually.of_forall fun ω => by cases ω <;> norm_num [M, L, A, X]
