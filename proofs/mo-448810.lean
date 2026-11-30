import OMAStatements.S_mo_448810

open MeasureTheory Set Metric OMA.S_mo_448810
open scoped ENNReal

private theorem unboundedIntegral {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    [NullSingletonClass ν] (hν : ν ≠ 0) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧ (∀ x, g x < ∞) ∧ (∫⁻ x, g x ∂ν) = ∞ := by
  obtain ⟨p, hp⟩ := ν.nonempty_support hν
  let m (r : ℝ) : ℝ≥0∞ := ν (closedBall p r)
  have hm : Monotone m := fun _ _ hab => measure_mono (closedBall_subset_closedBall hab)
  have hpos (r : ℝ) (hr : 0 < r) : 0 < m r :=
    (ν.mem_support_iff_forall p).mp hp _ (closedBall_mem_nhds p hr)
  let g := ({p}ᶜ : Set X).indicator (fun x => (m (dist x p))⁻¹ ^ 2)
  have hf : Measurable g :=
    (((hm.measurable.comp (continuous_id.dist continuous_const).measurable).inv).pow_const 2).indicator
      (measurableSet_singleton p).compl
  refine ⟨g, hf, ?_, ?_⟩
  · intro x
    by_cases hx : x = p
    · subst x
      simp [g]
    · rw [show g x = (m (dist x p))⁻¹ ^ 2 from indicator_of_mem hx _]
      exact ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr (hpos _ (dist_pos.mpr hx)).ne').lt_top
  · by_contra hne
    let a : ℝ≥0∞ := ∫⁻ x, g x ∂ν
    have ha : 0 < (a + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp [a, hne])
    obtain ⟨U, hsub, hU, hmass⟩ :=
      ({p} : Set X).exists_isOpen_lt_of_lt (μ := ν) ((a + 1)⁻¹) (by simpa using ha)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub (mem_singleton p)))
    let B := closedBall p (r / 2)
    have hsmall : m (r / 2) < (a + 1)⁻¹ :=
      (measure_mono ((closedBall_subset_ball (by linarith : r / 2 < r)).trans hrU)).trans_lt hmass
    have hlo : (m (r / 2))⁻¹ ^ 2 * m (r / 2) ≤ a := by
      rw [← lintegral_indicator_const (s := B) isClosed_closedBall.measurableSet]
      apply lintegral_mono_ae
      filter_upwards [ν.ae_ne p] with x hx
      by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, show g x = (m (dist x p))⁻¹ ^ 2 from indicator_of_mem hx _]
        gcongr
        exact hm (mem_closedBall.mp hxB)
      · rw [indicator_of_notMem hxB]
        exact bot_le
    rw [pow_two, mul_assoc, ENNReal.inv_mul_cancel (hpos _ (by positivity)).ne'
      (measure_ne_top ν _), mul_one] at hlo
    have hinv : a + 1 < (m (r / 2))⁻¹ := by
      simpa using ENNReal.inv_lt_inv.mpr hsmall
    have : a + 1 < a := hinv.trans_le hlo
    exact (not_lt_of_ge le_self_add) this

theorem OMA.solution : type_of% @OMA.S_mo_448810.main := by
  classical
  intro d hd μ _ _ F hF hμF
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    change (0 : ℕ) = 1 at this
    omega
  let z : Matrix.SpecialLinearGroup (Fin d) ℤ :=
    Matrix.SpecialLinearGroup.transvection hij 1
  let γ : Γ d := ⟨_, ⟨z, rfl⟩⟩
  have hγ : γ ≠ 1 := by
    intro h
    have he := congrArg (fun a : Γ d => (a : G d) i j) h
    change (Int.castRingHom ℝ (Matrix.transvection i j (1 : ℤ) i j)) =
      (1 : G d) i j at he
    simp [Matrix.transvection, hij] at he
  let F' := (fun x => x * (γ : G d)) '' F
  have hm : MeasurableSet F' := (Homeomorph.mulRight (γ : G d)).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hF.1
  have hnull : AEDisjoint μ F' F := by
    simpa [F'] using hF.2.2 hγ
  have hmass : μ F' = 1 := by
    rw [show F' = (fun x => x * ((γ⁻¹ : Γ d) : G d)) ⁻¹' F by
      ext x
      simp [F']]
    rw [(measurePreserving_mul_right μ ((γ⁻¹ : Γ d) : G d)).measure_preimage hF.1.nullMeasurableSet, hμF]
  refine ⟨F', ⟨hm, ?_, ?_⟩, hmass, ?_⟩
  · filter_upwards [hF.2.1] with x hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a * γ, x * (a : G d), ha, by simp [mul_assoc]⟩
  · intro a b hab
    have hne : γ * a ≠ γ * b := fun h => hab (mul_left_cancel h)
    simpa only [F', image_image, Subgroup.coe_mul, mul_assoc] using hF.2.2 hne
  let : MetricSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MetricSpace (Fin d → Fin d → ℝ))
  let : MetricSpace (G d) := inferInstanceAs (MetricSpace {A : Matrix (Fin d) (Fin d) ℝ // A.det = 1})
  let : SecondCountableTopology (G d) :=
    inferInstanceAs (SecondCountableTopology {a : Fin d → Fin d → ℝ // Matrix.det a = 1})
  let path (t : ℝ) : G d := Matrix.SpecialLinearGroup.transvection hij t
  have hpath t : path t i j = t := by
    simp [path, Matrix.SpecialLinearGroup.transvection_coe, hij]
  have hcont : Continuous path := by
    apply (Topology.IsInducing.subtypeVal (t := {A : Matrix (Fin d) (Fin d) ℝ | A.det = 1})).continuous_iff.mpr
    change Continuous (fun t : ℝ => Matrix.transvection i j t)
    apply continuous_matrix
    intro a b
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    split
    · exact continuous_const.add continuous_id
    · exact continuous_const
  let K := path '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image hcont
  have hKi : K.Infinite :=
    (Set.Icc_infinite zero_lt_one).image (fun a _ b _ e => (hpath a).symm.trans
      ((congrArg (fun x : G d => x i j) e).trans (hpath b)))
  have hsingle : NullSingletonClass μ := by
    constructor
    intro x
    by_contra h
    apply (hK.measure_lt_top (μ := μ)).ne (hKi.meas_eq_top ⟨μ {x}, h, ?_⟩)
    intro y _
    rw [Measure.haar_singleton μ x, Measure.haar_singleton μ y]
  let ν := μ.restrict F'
  have hν : ν univ = 1 := by simpa [ν] using hmass
  let : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  let : NullSingletonClass μ := hsingle
  have hnz : ν ≠ 0 := by
    intro heq
    simp [heq] at hν
  obtain ⟨g, hgm, hgfin, hg⟩ := unboundedIntegral ν hnz
  let f := F'.indicator g
  refine ⟨f, hgm.indicator hm, fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ F'
    · simpa [f, indicator_of_mem hx] using hgfin x
    · simp [f, indicator_of_notMem hx]
  · have hz : ∀ᵐ x ∂(μ.restrict F), x ∉ F' := by
      rw [ae_iff]
      push Not
      simpa [Measure.restrict_apply hm] using hnull.eq
    have heq : f =ᵐ[μ.restrict F] 0 := hz.mono fun x hx => indicator_of_notMem hx _
    rw [lintegral_congr_ae heq]
    simp
  · exact (lintegral_congr_ae ((ae_restrict_mem hm).mono fun x hx =>
      indicator_of_mem hx _)).trans hg
