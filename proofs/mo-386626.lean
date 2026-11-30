import OMAStatements.S_mo_386626
import Mathlib

open MeasureTheory Set OMA.S_mo_386626

private theorem mem_samples_some (x y : ℚ) : ∃ k, x ∈ samples k ∧ y ∈ samples k := by
  let k := max (max x.num.natAbs x.den) (max y.num.natAbs y.den)
  have hmem (q : ℚ) (hn : q.num.natAbs ≤ k) (hd : q.den ≤ k) : q ∈ samples k := by
    refine Finset.mem_biUnion.2 ⟨q.num, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    exact Finset.mem_image.2 ⟨q.den, Finset.mem_Icc.2 ⟨q.den_pos, hd⟩, Rat.num_div_den q⟩
  exact ⟨k, hmem x (by dsimp [k]; omega) (by dsimp [k]; omega),
    hmem y (by dsimp [k]; omega) (by dsimp [k]; omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_386626.main := by
  classical
  intro μ
  let U (r n : ℕ) := ⋃ k, test r n k
  let A (r : ℕ) := ⋂ n, U r n
  have hcube : IsCompact cube := isCompact_Icc
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hcube.measure_lt_top.ne
  have htpos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity
  have htest (r n k : ℕ) : MeasurableSet (test r n k) := by
    have he : test r n k = ⋃ (x : ℚ) (_ : x ∈ samples k) (y : ℚ) (_ : y ∈ samples k),
        {c | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧ ∀ i, |value (c i) (x, y)| < tolerance n} := by
      ext c
      simp only [test, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [he]
    refine MeasurableSet.iUnion (fun x ↦ MeasurableSet.iUnion (fun _ ↦
      MeasurableSet.iUnion (fun y ↦ MeasurableSet.iUnion (fun _ ↦ ?_))))
    by_cases h : |(x : ℝ)| < r ∧ |(y : ℝ)| < r
    · have he' : {c : Coefficients | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧
          ∀ i, |value (c i) (x, y)| < tolerance n} =
          ⋂ i : Fin 2, {c | |value (c i) (x, y)| < tolerance n} := by
        ext c
        simp [h.1, h.2]
      rw [he']
      refine MeasurableSet.iInter fun i ↦ (isOpen_lt ?_ continuous_const).measurableSet
      unfold value
      fun_prop
    · suffices {c : Coefficients | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧
          ∀ i, |value (c i) (x, y)| < tolerance n} = ∅ by rw [this]; exact MeasurableSet.empty
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ hh ↦ h ⟨hh.1, hh.2.1⟩
  have hmonoK (r n : ℕ) : Monotone (test r n) := by
    have hm : Monotone samples := by
      intro j k hjk q hq
      obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨d, hden, rfl⟩ := Finset.mem_image.mp hd
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_image.mpr ⟨d, ?_, rfl⟩⟩
      · have := Finset.mem_Icc.mp hp
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp hden
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    intro j k hjk c ⟨x, hx, y, hy, hh⟩
    exact ⟨x, hm hjk hx, y, hm hjk hy, hh⟩
  have hanti (r : ℕ) : Antitone (U r) := by
    intro j k hjk c hc
    obtain ⟨l, x, hx, y, hy, hxr, hyr, hf⟩ := mem_iUnion.mp hc
    refine mem_iUnion.mpr ⟨l, x, hx, y, hy, hxr, hyr, fun i ↦ (hf i).trans_le ?_⟩
    unfold tolerance
    gcongr
  have hmonoR : Monotone A := by
    intro r t hrt c hc
    refine mem_iInter.mpr fun n ↦ ?_
    obtain ⟨k, x, hx, y, hy, hxr, hyr, hf⟩ := mem_iUnion.mp (mem_iInter.mp hc n)
    have hr : (r : ℝ) ≤ t := by exact_mod_cast hrt
    exact mem_iUnion.mpr ⟨k, x, hx, y, hy, hxr.trans_le hr, hyr.trans_le hr, hf⟩
  have heq : {c : Coefficients | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} = ⋃ r, A r := by
    ext c
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨r, hr⟩ := exists_nat_gt (max |z.1| |z.2|)
      refine mem_iUnion.mpr ⟨r, mem_iInter.mpr fun n ↦ ?_⟩
      let W : Set (ℝ × ℝ) := {w | |w.1| < r ∧ |w.2| < r ∧
        ∀ i, |value (c i) w| < tolerance n}
      have hW : IsOpen W := by
        have hval (i : Fin 2) : Continuous (fun w ↦ |value (c i) w|) := by
          unfold value
          fun_prop
        have ho := (isOpen_lt continuous_fst.abs (continuous_const (y := (r : ℝ)))).inter
          ((isOpen_lt continuous_snd.abs (continuous_const (y := (r : ℝ)))).inter
            (isOpen_iInter_of_finite (fun i ↦ isOpen_lt (hval i)
              (continuous_const (y := tolerance n)))))
        convert ho using 1
        ext w
        simp only [W, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      have hne : W.Nonempty := ⟨z, (le_max_left ..).trans_lt hr, (le_max_right ..).trans_lt hr,
        fun i ↦ by simp [hz i, htpos n]⟩
      have hd := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
      obtain ⟨⟨x, y⟩, hxy⟩ := hd.exists_mem_open hW hne
      obtain ⟨k, hx, hy⟩ := mem_samples_some x y
      exact mem_iUnion.mpr ⟨k, x, hx, y, hy, hxy⟩
    · intro hc
      obtain ⟨r, hr⟩ := mem_iUnion.mp hc
      let K : Set (ℝ × ℝ) := Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r
      let F (z : ℝ × ℝ) := |value (c 0) z| + |value (c 1) z|
      have hF : Continuous F := by unfold F value; fun_prop
      have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have hne : K.Nonempty := ⟨(0, 0), ⟨by linarith, hr0⟩, ⟨by linarith, hr0⟩⟩
      obtain ⟨z, _, hz⟩ := hK.exists_isMinOn hne hF.continuousOn
      have hz0 : F z = 0 := by
        by_contra hh
        have hp : 0 < F z := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hh)
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / F z)
        obtain ⟨k, x, _, y, _, hx, hy, htestxy⟩ := mem_iUnion.mp (mem_iInter.mp hr n)
        have hz' : (↑x, ↑y) ∈ K := ⟨(abs_le.mp hx.le), (abs_le.mp hy.le)⟩
        have hl := hz hz'
        have hu : F (↑x, ↑y) < 2 * tolerance n := by
          dsimp [F]
          linarith [htestxy 0, htestxy 1]
        have hn' : 2 * tolerance n < F z := by
          unfold tolerance
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          have hn'' := (div_lt_iff₀ hp).mp hn
          nlinarith
        exact (not_lt_of_ge hl) (hu.trans hn')
      refine ⟨z, fun i ↦ ?_⟩
      have h0 : |value (c 0) z| = 0 := by
        dsimp [F] at hz0
        linarith [abs_nonneg (value (c 0) z), abs_nonneg (value (c 1) z)]
      have h1 : |value (c 1) z| = 0 := by
        dsimp [F] at hz0
        linarith [abs_nonneg (value (c 0) z), abs_nonneg (value (c 1) z)]
      fin_cases i
      · exact abs_eq_zero.mp h0
      · exact abs_eq_zero.mp h1
  rw [heq, hmonoR.measure_iUnion]
  congr 1
  apply iSup_congr
  intro r
  rw [(hanti r).measure_iInter
    (fun n ↦ (MeasurableSet.iUnion (htest r n)).nullMeasurableSet)
    ⟨0, (measure_lt_top μ _).ne⟩]
  exact iInf_congr fun n ↦ (hmonoK r n).measure_iUnion
