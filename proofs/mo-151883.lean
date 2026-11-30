import OMAStatements.S_mo_151883

open OMA.S_mo_151883 MeasureTheory ProbabilityTheory Set
open scoped ENNReal OMA.S_mo_151883

private theorem embedding {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace.SeparableSpace B] :
    ∃ j : B →L[ℝ] HilbertSequences, Function.Injective j := by
  classical
  let v := TopologicalSpace.denseSeq B
  choose f hf hfv using fun n : ℕ => exists_dual_vector'' ℝ (v n)
  have hZero (x : B) (hx : ∀ n, f n x = 0) : x = 0 := by
    by_contra hne
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq B).exists_dist_lt x
      (show 0 < ‖x‖ / 3 by positivity)
    have hbound := (f n).le_opNorm (v n - x)
    rw [map_sub, hx n, hfv n, sub_zero] at hbound
    change ‖‖v n‖‖ ≤ _ at hbound
    rw [norm_norm] at hbound
    change dist x (v n) < _ at hn
    have h₁ : ‖v n‖ ≤ ‖v n - x‖ :=
      hbound.trans (by simpa using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (v n - x)))
    have h₂ := norm_add_le (x - v n) (v n)
    rw [sub_add_cancel] at h₂
    rw [dist_eq_norm] at hn
    rw [norm_sub_rev] at h₁
    linarith
  let w (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  have hm : Memℓp w 2 := by
    apply memℓp_gen
    have hsum : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr fun n => ?_
    simp only [w, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n)]
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast,
      ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  let wn : HilbertSequences := ⟨w, hm⟩
  have hbd (x : B) (n : ℕ) : ‖w n * f n x‖ ≤ ‖(‖x‖ • wn) n‖ := by
    rw [norm_mul, lp.coeFn_smul]
    change ‖w n‖ * ‖f n x‖ ≤ ‖‖x‖ * w n‖
    rw [norm_mul, norm_norm, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left
      ((f n).le_opNorm x |>.trans (by simpa using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg x)))
      (norm_nonneg _)
  let J (x : B) : HilbertSequences :=
    ⟨fun n => w n * f n x, (lp.memℓp (‖x‖ • wn)).mono' (hbd x)⟩
  let A : B →ₗ[ℝ] HilbertSequences :=
    ⟨⟨J, by
      intro x y
      ext n
      change w n * f n (x + y) = w n * f n x + w n * f n y
      rw [map_add, mul_add]⟩, by
      intro a x
      ext n
      simp [J, mul_left_comm]⟩
  have hn (x : B) : ‖A x‖ ≤ ‖wn‖ * ‖x‖ := by
    change ‖J x‖ ≤ _
    have hh := lp.norm_mono (p := (2 : ℝ≥0∞)) (by norm_num)
      (x := J x) (y := ‖x‖ • wn) (hbd x)
    simpa only [norm_smul, norm_norm, mul_comm ‖x‖] using hh
  refine ⟨A.mkContinuous ‖wn‖ hn, ?_⟩
  intro x y hxy
  apply sub_eq_zero.mp
  apply hZero
  intro n
  have h := congrArg (fun l : HilbertSequences => l n) hxy
  change w n * f n x = w n * f n y at h
  rw [map_sub, mul_left_cancel₀ (ne_of_gt (hw n)) h, sub_self]

private theorem ac_map_iff {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {j : X → Y} (hj : MeasurableEmbedding j) {ν μ : Measure X} :
    ν.map j ≪ μ.map j ↔ ν ≪ μ := by
  constructor
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro S _ hS
    have hzero : μ.map j (j '' S) = 0 := by
      rw [hj.map_apply, preimage_image_eq _ hj.injective, hS]
    have hz := h hzero
    rwa [hj.map_apply, preimage_image_eq _ hj.injective] at hz
  · exact fun h => h.map hj.measurable

theorem OMA.solution : type_of% @OMA.S_mo_151883.main := by
  intro B _ _ _ _ _ _ Q hQ hCentered
  let := hQ
  obtain ⟨A, hA⟩ := embedding (B := B)
  let G := (LinearMap.range A.toLinearMap).topologicalClosure
  let j : B →L[ℝ] G := A.codRestrict G (fun x => subset_closure ⟨x, rfl⟩)
  have hj : Function.Injective j := fun _ _ h => hA (congrArg Subtype.val h)
  have hDense : DenseRange j := by
    intro y
    rw [closure_subtype, ← range_comp]
    exact y.property
  let : TopologicalSpace.SeparableSpace G := hDense.separableSpace j.continuous
  have hJ : MeasurableEmbedding j := j.continuous.measurable.measurableEmbedding hj
  let W := Q.map j
  have hImage (S : Set B) : W (j '' S) = Q S := by
    rw [show W = Q.map j from rfl, hJ.map_apply, preimage_image_eq _ hj]
  have hW : W (range j) = 1 := by
    rw [← image_univ, hImage, measure_univ]
  refine ⟨G, j, isClosed_closure, hj, hDense, W, ?_, ?_, hJ.measurableSet_range, hW,
    fun S _ => hImage S, ?_⟩
  · unfold W
    infer_instance
  · intro L
    rw [show W = Q.map j from rfl, integral_map hJ.measurable.aemeasurable
      L.continuous.aestronglyMeasurable]
    exact hCentered (L.comp j)
  · have hShift (x : B) :
        W.map (fun y => j x + y) = (Q.map (fun y => x + y)).map j := by
      dsimp only [W]
      rw [Measure.map_map (by fun_prop) hJ.measurable,
        Measure.map_map hJ.measurable (by fun_prop)]
      congr 1
      funext y
      exact (map_add j _ _).symm
    have hCM (x : B) : CMRanges W (j x) ↔ CMRanges Q x := by
      unfold CMRanges
      rw [hShift]
      exact and_congr (ac_map_iff hJ) (ac_map_iff hJ)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hCM x).mpr hx
    · intro hy
      by_cases h : y ∈ range j
      · obtain ⟨x, rfl⟩ := h
        exact ⟨x, (hCM x).mp hy, rfl⟩
      · exfalso
        have hz : W.map (fun z => y + z) (range j) = 0 := by
          rw [show W = Q.map j from rfl, Measure.map_map (by fun_prop) hJ.measurable,
            Measure.map_apply (by fun_prop) hJ.measurableSet_range]
          have hEmpty : ((fun z : G => y + z) ∘ j) ⁻¹' range j = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            rintro z ⟨w, hw⟩
            apply h
            refine ⟨w - z, ?_⟩
            change j w = y + j z at hw
            rw [map_sub, hw]
            exact add_sub_cancel_right _ _
          rw [hEmpty, measure_empty]
        have h0 := hy.2 hz
        rw [hW] at h0
        exact one_ne_zero h0
