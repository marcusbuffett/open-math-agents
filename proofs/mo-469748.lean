import OMAStatements.S_mo_469748

open MeasureTheory Set Filter Topology OMA.S_mo_469748
open scoped ENNReal BigOperators

private theorem wpos (t : ℝ) : 0 < bandWeight t := by unfold bandWeight; positivity
private theorem wle (t : ℝ) : bandWeight t ≤ 1 := by
  unfold bandWeight
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos t])

private theorem wstrict : StrictAnti bandWeight := by
  intro x y hxy
  unfold bandWeight
  exact (inv_lt_inv₀ (show (0 : ℝ) < 1 + Real.exp y by positivity)
    (show (0 : ℝ) < 1 + Real.exp x by positivity)).mpr
    (add_lt_add_right (Real.exp_lt_exp.mpr hxy) 1)

private theorem left_mass (t : ℝ) : interpolant t leftBand = ENNReal.ofReal (bandWeight t) := by
  have h : leftBand ∩ rightBand = ∅ := by
    ext x
    simp only [leftBand, rightBand, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
    linarith
  have hm : MeasurableSet leftBand := measurableSet_Icc
  rw [interpolant, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hm, Measure.restrict_apply hm, inter_self, h]
  norm_num [leftBand]

private theorem right_mass (t : ℝ) : interpolant t rightBand = ENNReal.ofReal (1 - bandWeight t) := by
  have h : rightBand ∩ leftBand = ∅ := by
    ext x
    simp only [leftBand, rightBand, mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩
    linarith
  have hm : MeasurableSet rightBand := measurableSet_Icc
  rw [interpolant, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hm, Measure.restrict_apply hm, inter_self, h]
  norm_num [rightBand]

private theorem probability (t : ℝ) : IsProbabilityMeasure (interpolant t) := by
  constructor
  have h := ENNReal.ofReal_add (wpos t).le (sub_nonneg.mpr (wle t))
  simp only [add_sub_cancel] at h
  norm_num [interpolant, Measure.add_apply, leftBand, rightBand] at ⊢
  simpa using h.symm

private theorem lower_transport (s t : ℝ) (_hst : s ≤ t) :
    ENNReal.ofReal (bandWeight s - bandWeight t) ≤
      transportSq (interpolant s) (interpolant t) := by
  apply le_sInf
  rintro _ ⟨π, hπ₁, hπ₂, rfl⟩
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' leftBand
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' rightBand
  have hA : MeasurableSet A := measurable_fst measurableSet_Icc
  have hB : MeasurableSet B := measurable_snd measurableSet_Icc
  have hmA : π A = ENNReal.ofReal (bandWeight s) := by
    rw [← left_mass s, ← hπ₁, Measure.map_apply measurable_fst (show MeasurableSet leftBand from measurableSet_Icc)]
  have hmB : π B = ENNReal.ofReal (1 - bandWeight t) := by
    rw [← right_mass t, ← hπ₂, Measure.map_apply measurable_snd (show MeasurableSet rightBand from measurableSet_Icc)]
  have hmπ : IsProbabilityMeasure π := by
    constructor
    have hp := (probability s).measure_univ
    rwa [← hπ₁, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hp
  have h_union : π (A ∪ B) ≤ 1 := (measure_mono (subset_univ _)).trans_eq hmπ.measure_univ
  have ha := measure_union_add_inter (μ := π) A hB
  have hle : ENNReal.ofReal (bandWeight s - bandWeight t) ≤ π (A ∩ B) := by
    have hm := congrArg ENNReal.toReal ha
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hmA, hmB,
      ENNReal.toReal_ofReal (wpos s).le, ENNReal.toReal_ofReal (sub_nonneg.mpr (wle t))] at hm
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _) ).2
    have h_union' : (π (A ∪ B)).toReal ≤ 1 := by exact_mod_cast (ENNReal.toReal_mono (by simp) h_union)
    linarith
  refine hle.trans ?_
  rw [← lintegral_indicator_one (hA.inter hB)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A ∩ B
  · have hxy : z.1 ≤ 1 ∧ 2 ≤ z.2 := ⟨hz.1.2, hz.2.1⟩
    simp only [indicator_of_mem hz, Pi.one_apply, ← ENNReal.ofReal_one]
    gcongr
    nlinarith [sq_nonneg (z.2 - z.1 - 1)]
  · simp [indicator_of_notMem hz]

theorem OMA.solution : type_of% @OMA.S_mo_469748.main := by
  refine ⟨?_, fun t => ⟨probability t, ?_⟩, lower_transport, ?_⟩
  · intro t x ht ht'
    have hw (u : ℝ) : 1 - bandWeight u = Real.exp u * bandWeight u := by
      unfold bandWeight
      have hd : 0 < 1 + Real.exp u := by positivity
      field_simp [hd.ne']
      ring
    by_cases ha : x ∈ leftBand
    · simp only [density, if_pos ha]
      ring
    by_cases hb : x ∈ rightBand
    · simp only [density, if_neg ha, if_pos hb, hw, Real.exp_zero, one_mul]
      rw [Real.mul_rpow (Real.exp_pos _).le (wpos _).le, ← Real.exp_mul, one_mul]
      ring
    · simp [density, ha, hb, Real.zero_rpow ht.ne']
  · have hA : (Icc (0 : ℝ) 3)ᶜ ∩ leftBand = ∅ := by
      ext x
      simp only [leftBand, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h₀, h₁⟩
      exact h ⟨h₀, by linarith⟩
    have hB : (Icc (0 : ℝ) 3)ᶜ ∩ rightBand = ∅ := by
      ext x
      simp only [rightBand, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h₀, h₁⟩
      exact h ⟨by linarith, h₁⟩
    simp [interpolant, Measure.add_apply, Measure.restrict_apply measurableSet_Icc.compl, hA, hB]
  · rintro ⟨m, hm, h⟩
    let a : ℝ := 1 / 4
    let b : ℝ := 3 / 4
    let D := bandWeight a - bandWeight b
    let I := ∫ u in a..b, m u
    have hab : a < b := by norm_num [a, b]
    have hD : 0 < D := sub_pos.mpr (wstrict hab)
    have hI : 0 ≤ I := (h a b (by norm_num [a]) hab (by norm_num [b])).1
    obtain ⟨N, hN⟩ := exists_nat_gt (I ^ 2 / D)
    have hNpos : (0 : ℝ) < N := (div_nonneg (sq_nonneg _) hD.le).trans_lt hN
    have hwm : Continuous bandWeight := by
      unfold bandWeight
      exact (continuous_const.add Real.continuous_exp).inv₀ fun t =>
        ne_of_gt (show (0 : ℝ) < 1 + Real.exp t by positivity)
    let w (i : ℕ) := bandWeight a - (i : ℝ) / N * D
    have hcut (i : ℕ) : ∃ t ∈ Icc a b, bandWeight t = w (min i N) := by
      have hlow : bandWeight b ≤ w (min i N) := by
        have hfrac : ((min i N : ℕ) : ℝ) / N ≤ 1 :=
          (div_le_one hNpos).mpr (by exact_mod_cast min_le_right i N)
        have hle := mul_le_mul_of_nonneg_right hfrac hD.le
        dsimp [w]
        dsimp [D] at hle ⊢
        linarith
      have hhigh : w (min i N) ≤ bandWeight a := by
        dsimp [w]
        exact sub_le_self _ (by positivity)
      exact intermediate_value_Icc' hab.le hwm.continuousOn ⟨hlow,hhigh⟩
    choose v hv hvw using hcut
    have hdiff (i : ℕ) (hi : i < N) :
        bandWeight (v i) - bandWeight (v (i + 1)) = D / N := by
      rw [hvw, hvw, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      simp only [w, Nat.cast_succ]
      ring
    have hinc (i : ℕ) (hi : i < N) : v i < v (i + 1) := by
      apply wstrict.lt_iff_gt.mp
      exact sub_pos.mp ((hdiff i hi).symm ▸ div_pos hD hNpos)
    have hrect (i : ℕ) (hi : i < N) : Real.sqrt (D / N) ≤ ∫ u in v i..v (i + 1), m u := by
      have H := h (v i) (v (i + 1)) (lt_of_lt_of_le (by norm_num [a]) (hv i).1)
        (hinc i hi) (lt_of_le_of_lt (hv (i + 1)).2 (by norm_num [b]))
      have ht := (lower_transport _ _ (hinc i hi).le).trans H.2
      rw [hdiff i hi] at ht
      have hp : D / N ≤ (∫ u in v i..v (i + 1), m u) ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ht
      exact (Real.sqrt_le_iff.mpr ⟨H.1, hp⟩)
    have hv0 : v 0 = a := by
      apply wstrict.injective
      simp [hvw, w]
    have hvN : v N = b := by
      apply wstrict.injective
      rw [hvw, min_self]
      simp only [w, div_self hNpos.ne', one_mul, D, sub_sub_cancel]
    have hinterval (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
        IntervalIntegrable m volume x y := by
      refine hm.mono_set ?_
      rw [uIcc_of_le zero_le_one]
      apply uIcc_subset_Icc
      · exact ⟨(show 0 ≤ a by norm_num [a]).trans hx.1, hx.2.trans (show b ≤ 1 by norm_num [b])⟩
      · exact ⟨(show 0 ≤ a by norm_num [a]).trans hy.1, hy.2.trans (show b ≤ 1 by norm_num [b])⟩
    have hsum (k : ℕ) : (∑ i ∈ Finset.range k, ∫ u in v i..v (i + 1), m u) =
        ∫ u in v 0..v k, m u := by
      induction k with
      | zero => simp
      | succ k hk =>
        rw [Finset.sum_range_succ, hk, intervalIntegral.integral_add_adjacent_intervals
          (hinterval _ _ (hv _) (hv _)) (hinterval _ _ (hv _) (hv _))]
    have htotal : (N : ℝ) * Real.sqrt (D / N) ≤ I := by
      have hh := Finset.sum_le_sum (fun i hi => hrect i (Finset.mem_range.mp hi))
      rw [hsum, hv0, hvN] at hh
      simpa using hh
    have hprod : (N : ℝ) * D ≤ I ^ 2 := by
      have hh := pow_le_pow_left₀ (by positivity) htotal 2
      rw [mul_pow, Real.sq_sqrt (by positivity) ] at hh
      calc
        _ = (N : ℝ) ^ 2 * (D / N) := by field_simp
        _ ≤ _ := hh
    exact (not_le_of_gt ((div_lt_iff₀ hD).mp hN)) (by simpa [mul_comm] using hprod)
