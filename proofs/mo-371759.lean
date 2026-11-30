import OMAStatements.S_mo_371759

open OMA.S_mo_371759
open scoped BigOperators

open Filter MeasureTheory Set
open scoped Topology ENNReal

private def cell (n : ℕ) : Set ℝ :=
  let (m, j) := n.unpair
  if j ≤ m then Ico ((j : ℝ) / (m + 1)) ((j + 1 : ℝ) / (m + 1)) else ∅

private theorem measurableCell (n : ℕ) : MeasurableSet (cell n) := by
  cases h : n.unpair with
  | mk m j =>
    simp only [cell, h]
    split
    · exact measurableSet_Ico
    · exact MeasurableSet.empty

theorem OMA.solution : type_of% @OMA.S_mo_371759.main := by
  constructor
  · intro Ω E _ _ μ _ X Y hX
    exact ⟨tendstoInMeasure_of_tendsto_ae hX, exists_seq_tendstoInMeasure_atTop_iff hX⟩
  let μ : Measure ℝ := volume.restrict (Ico 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  let X : ℕ → ℝ → ℝ := fun n => (cell n).indicator (fun _ => 1)
  refine ⟨μ, hμ, X, fun n => measurable_const.indicator (measurableCell n), ?_, ?_⟩
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg, ?_⟩
    intro δ hδ
    apply eventually_atTop.mpr
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine ⟨Nat.pair M M + 1, fun n hn => ?_⟩
    obtain ⟨m, j, hmj⟩ : ∃ m j, n.unpair = (m, j) := ⟨_, _, rfl⟩
    have he : n = Nat.pair m j := by
      simpa [hmj] using (Nat.pair_unpair n).symm
    have hs : {x | ε ≤ ‖X n x - 0‖} ⊆ cell n := by
      intro x hx
      by_contra hnmem
      have hx' : ε ≤ 0 := by simpa [X, indicator_of_notMem hnmem] using hx
      linarith
    have hfinite : μ (cell n) ≠ ∞ := measure_ne_top _ _
    refine (measureReal_mono hs hfinite).trans_lt ?_
    by_cases hj : j ≤ m
    · have hMm : M ≤ m := by
        simp only [he, Nat.pair, lt_irrefl, not_lt.mpr hj, if_false] at hn
        by_contra! hm
        nlinarith [Nat.mul_le_mul hm.le hm.le]
      have hcell : cell n = Ico ((j : ℝ) / (m + 1)) ((j + 1 : ℝ) / (m + 1)) := by
        simp [cell, hj, he, Nat.unpair_pair]
      have hvol : volume.real (cell n) = 1 / (m + 1 : ℝ) := by
        rw [hcell, measureReal_def, Real.volume_Ico, ← sub_div]
        simp [show (0 : ℝ) ≤ m + 1 by positivity]
      calc
        μ.real (cell n) ≤ volume.real (cell n) := by
          apply ENNReal.toReal_mono
          · rw [hcell, Real.volume_Ico]
            simp
          · exact Measure.restrict_le_self _
        _ = 1 / (m + 1 : ℝ) := hvol
        _ ≤ 1 / (M + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hMm)
        _ < δ := hM
    · simpa [cell, he, Nat.unpair_pair, hj] using hδ
  · intro h
    have hmem : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
    have hn : ∀ᵐ x ∂μ, False := by
      filter_upwards [h, hmem] with x hx hI
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp hx (1 / 2) (by norm_num))
      let j := ⌊x * (N + 1 : ℝ)⌋₊
      have hpos : 0 ≤ x * (N + 1 : ℝ) := mul_nonneg hI.1 (by positivity)
      have hlow := Nat.floor_le hpos
      have hhigh := Nat.lt_floor_add_one (x * (N + 1 : ℝ))
      have hj : j ≤ N := by
        have hh : (j : ℝ) < (N : ℝ) + 1 :=
          hlow.trans_lt (by
            simpa using mul_lt_mul_of_pos_right hI.2 (show (0 : ℝ) < N + 1 by positivity))
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)
      have hxcell : x ∈ cell (Nat.pair N j) := by
        simp only [cell, Nat.unpair_pair, if_pos hj, mem_Ico]
        exact ⟨(div_le_iff₀ (by positivity)).mpr hlow,
          (lt_div_iff₀ (by positivity)).mpr hhigh⟩
      have habs := hN _ (Nat.left_le_pair N j)
      norm_num [X, indicator_of_mem hxcell, Real.dist_eq] at habs
    have hzero : μ = 0 := by simpa using hn
    have hone : μ univ = 1 := hμ.measure_univ
    rw [hzero] at hone
    simp at hone
