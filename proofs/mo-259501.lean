import OMAStatements.S_mo_259501
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_259501
open scoped Topology ENNReal

private theorem boxClosed {n : ℕ} (a : Fin n → ℝ) : IsClosed (Box a) := by
  rw [show Box a = ⋂ i, {x : E n | |x i| ≤ a i} by ext; simp [Box]]
  exact isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const

private theorem boxContinuous {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ]
    (hm : ∀ i : Fin n, μ.map (fun x ↦ x i) = gaussianReal 0 1) :
    Continuous (fun a ↦ (μ (Box a)).toReal) := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hnull (i : Fin n) (r : ℝ) : ∀ᵐ x ∂μ, x i ≠ r := by
    rw [ae_iff]
    rw [show {x : E n | ¬x i ≠ r} = (fun x : E n ↦ x i) ⁻¹' {r} by
      ext x
      simp]
    rw [← Measure.map_apply (PiLp.continuous_apply 2 _ i).measurable (measurableSet_singleton _),
      hm, measure_singleton]
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (ENNReal.continuousAt_toReal (measure_ne_top μ (Box a))).tendsto.comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (boxClosed a).measurableSet
    (fun b ↦ (boxClosed b).measurableSet)
  have hne : ∀ᵐ x ∂μ, ∀ i, |x i| ≠ a i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hnull i (a i), hnull i (-a i)] with x h₁ h₂
    by_cases h : 0 ≤ x i
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      intro heq
      apply h₂
      linarith
  filter_upwards [hne] with x hx
  have hstable (i : Fin n) : ∀ᶠ b in 𝓝 a, |x i| ≤ b i ↔ |x i| ≤ a i := by
    rcases (hx i).lt_or_gt with h | h
    · filter_upwards [continuousAt_const.eventually_lt (continuous_apply i).continuousAt h]
        with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [(continuous_apply i).continuousAt.eventually_lt continuousAt_const h]
        with b hb
      exact iff_of_false (not_le.mpr hb) (not_le.mpr h)
  filter_upwards [Filter.eventually_all.mpr hstable] with b hb
  exact forall_congr' hb

theorem OMA.solution : type_of% @OMA.S_mo_259501.main := by
  intro n μ _ hm
  classical
  let cube : Fin n → ℝ := fun _ ↦ 1 / 2
  have hcube : Feasible cube := by
    constructor
    · intro i
      norm_num [cube]
    · norm_num [cube]
  by_cases hp : ∃ b, Feasible b ∧ 0 < μ (Box b)
  · obtain ⟨ref, href, hrefpos⟩ := hp
    let _ : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (by norm_num)
    have he : ∀ᶠ d : ℝ in 𝓝 0, gaussianReal 0 1 (Icc (0 - d) (0 + d)) < μ (Box ref) :=
      (tendsto_measure_Icc (gaussianReal 0 1) 0).eventually (Iio_mem_nhds hrefpos)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp he
    let d := r / 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hsmall : gaussianReal 0 1 (Icc (-d) d) < μ (Box ref) := by
      have hmemb : d ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
        dsimp [d]
        linarith
      simpa using hb d hmemb
    have hdiscard (a : Fin n → ℝ) (i : Fin n) (hi : a i < d) :
        μ (Box a) < μ (Box ref) := by
      apply lt_of_le_of_lt _ hsmall
      rw [← hm i, Measure.map_apply (PiLp.continuous_apply 2 _ i).measurable measurableSet_Icc]
      exact measure_mono fun x hx ↦ abs_le.mp ((hx i).trans hi.le)
    let low := (2 * d) ^ (n - 1)
    have hlow : 0 < low := by dsimp [low]; positivity
    let high := 1 / (2 * low)
    have hupper (a : Fin n → ℝ) (ha : Feasible a) (hl : ∀ i, d ≤ a i) (i : Fin n) :
        a i ≤ high := by
      have hp : low ≤ ∏ j ∈ (Finset.univ.erase i), 2 * a j := by
        calc
          low = ∏ _j ∈ (Finset.univ.erase i), 2 * d := by simp [low]
          _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun j _ ↦ by linarith [hl j])
      have hprod : (∏ j ∈ (Finset.univ.erase i), 2 * a j) * (2 * a i) = 1 := by
        rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        exact ha.2
      have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2 * a i by linarith [ha.1 i])
      rw [hprod] at hmul
      apply (le_div_iff₀ (show 0 < 2 * low by positivity)).mpr
      linarith only [hmul]
    let K : Set (Fin n → ℝ) := Icc (fun _ ↦ d) (fun _ ↦ high) ∩ {a | (∏ i, 2 * a i) = 1}
    have hK : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_eq (continuous_finsetProd _ fun i _ ↦
        continuous_const.mul (continuous_apply i)) continuous_const)
    have hin (a : Fin n → ℝ) (ha : Feasible a) (hl : ∀ i, d ≤ a i) : a ∈ K :=
      ⟨⟨hl, hupper a ha hl⟩, ha.2⟩
    have hrefK : ref ∈ K := by
      apply hin ref href
      intro i
      by_contra! hi
      exact (lt_irrefl _ (hdiscard ref i hi))
    obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn ⟨ref, hrefK⟩ (boxContinuous μ hm).continuousOn
    have hle (b : Fin n → ℝ) (hb : b ∈ K) : μ (Box b) ≤ μ (Box a) :=
      (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp (hmax hb)
    refine ⟨a, ⟨fun i ↦ hd.trans_le (ha.1.1 i), ha.2⟩, ?_⟩
    intro b hb
    by_cases hl : ∀ i, d ≤ b i
    · exact hle b (hin b hb hl)
    · push Not at hl
      obtain ⟨i, hi⟩ := hl
      exact (hdiscard b i hi).le.trans (hle ref hrefK)
  · refine ⟨cube, hcube, fun b hb ↦ ?_⟩
    have hz : μ (Box b) = 0 := le_zero_iff.mp (le_of_not_gt fun h ↦ hp ⟨b, hb, h⟩)
    simp [hz]
