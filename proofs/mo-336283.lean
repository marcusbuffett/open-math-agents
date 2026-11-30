import OMAStatements.S_mo_336283

open MeasureTheory Filter Topology Set
open scoped ENNReal

set_option maxHeartbeats 2000000 in
private theorem fieldRepresentative {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (U : Ω → Lp ℝ 2 μ) (hU : Measurable[_, borel (Lp ℝ 2 μ)] U) :
    ∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω := by
  classical
  let L := Lp ℝ 2 μ
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq L
  let r : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hex (n : ℕ) (ω : Ω) : ∃ k, dist (d k) (U ω) < r n := by
    have hu : U ω ∈ closure (range d) := hd (U ω)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hu _ (hr n)
    exact ⟨k, by rw [dist_comm]; exact hk⟩
  let k (n : ℕ) (ω : Ω) := Nat.find (hex n ω)
  have hkm (n : ℕ) : Measurable (k n) := measurable_find (hex n) fun j =>
    measurableSet_lt (measurable_const.dist hU) measurable_const
  let g (n : ℕ) (ω : Ω) := d (k n ω)
  have hg_dist (n : ℕ) (ω : Ω) : ‖g n ω - U ω‖ < r n := by
    rw [← dist_eq_norm]
    exact Nat.find_spec (hex n ω)
  let D : ℕ → Ω → L
    | 0, ω => g 0 ω
    | n + 1, ω => g (n + 1) ω - g n ω
  let b (j : ℕ) : X → ℝ := ((Lp.aestronglyMeasurable (d j)).aemeasurable).mk (d j)
  have hbm (j : ℕ) : Measurable (b j) :=
    ((Lp.aestronglyMeasurable (d j)).aemeasurable).measurable_mk
  have hbe (j : ℕ) : (d j : X → ℝ) =ᵐ[μ] b j :=
    ((Lp.aestronglyMeasurable (d j)).aemeasurable).ae_eq_mk
  have hcomp : Measurable (fun q : ℕ × X => b q.1 q.2) :=
    measurable_from_prod_countable_right hbm
  let G (n : ℕ) (q : Ω × X) := b (k n q.1) q.2
  have hGm (n : ℕ) : Measurable (G n) :=
    hcomp.comp (((hkm n).comp measurable_fst).prodMk measurable_snd)
  let V : ℕ → Ω × X → ℝ
    | 0, q => G 0 q
    | n + 1, q => G (n + 1) q - G n q
  have hVm (n : ℕ) : Measurable (V n) := by
    cases n with
    | zero => exact hGm 0
    | succ n => exact (hGm (n + 1)).sub (hGm n)
  refine ⟨fun q => ∑' n, V n q, Measurable.tsum hVm, fun ω => ?_⟩
  have hgeo : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnorm : Summable (fun n => ‖D n ω‖) := by
    apply (summable_nat_add_iff 1).mp
    have hs : Summable (fun n : ℕ => r (n + 1)) := (summable_nat_add_iff 1).mpr hgeo
    refine (hs.add hgeo).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    change ‖g (n + 1) ω - g n ω‖ ≤ r (n + 1) + r n
    calc
      _ ≤ ‖g (n + 1) ω - U ω‖ + ‖g n ω - U ω‖ := by
        simpa [norm_sub_rev (g n ω) (U ω)] using
          (norm_sub_le_norm_sub_add_norm_sub (g (n + 1) ω) (U ω) (g n ω))
      _ ≤ _ := add_le_add (hg_dist _ _).le (hg_dist _ _).le
  have hsum : (∑' n, D n ω) = U ω := by
    have hp (n : ℕ) : (∑ i ∈ Finset.range (n + 1), D i ω) = g n ω := by
      induction n with
      | zero => simp [D]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [D]
        abel
    have ht : Tendsto (fun n => g n ω) atTop (𝓝 (U ω)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hg_dist n ω).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hs := (hnorm.of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hs.congr hp) ht
  have hfin : (∑' n, ‖D n ω‖ₑ) ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have he (n : ℕ) : (fun x => V n (ω, x)) =ᵐ[μ] D n ω := by
    cases n with
    | zero => exact (hbe (k 0 ω)).symm
    | succ n =>
      filter_upwards [(hbe (k (n + 1) ω)).symm, (hbe (k n ω)).symm,
        Lp.coeFn_sub (g (n + 1) ω) (g n ω)] with x h1 h2 h3
      change b (k (n + 1) ω) x - b (k n ω) x = (g (n + 1) ω - g n ω) x
      rw [h1, h2]
      exact h3.symm
  have hall : ∀ᵐ x ∂μ, ∀ n, V n (ω, x) = D n ω x := ae_all_iff.mpr he
  have ht := Lp.coeFn_tsum hfin
  rw [hsum] at ht
  filter_upwards [hall, ht] with x hx htx
  exact (tsum_congr hx).trans htx.symm

theorem OMA.solution : type_of% @OMA.S_mo_336283.main := by
  intro Ω X _ _ μ _ _ U hU
  obtain ⟨u, hu, hrep⟩ := fieldRepresentative μ U hU
  refine ⟨⟨u, hu, hrep⟩, ?_, fun c => ?_⟩
  · have he : {ω | ∀ᵐ x ∂μ, 0 ≤ U ω x} =
        (fun ω => μ (Prod.mk ω ⁻¹' {q | u q < 0})) ⁻¹' {0} := by
      ext ω
      change (∀ᵐ x ∂μ, 0 ≤ U ω x) ↔ μ (Prod.mk ω ⁻¹' {q | u q < 0}) = 0
      rw [measure_eq_zero_iff_ae_notMem]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt]
      constructor
      · intro h
        filter_upwards [h, hrep ω] with x hx he
        exact he ▸ hx
      · intro h
        filter_upwards [h, hrep ω] with x hx he
        exact he ▸ hx
    rw [he]
    exact (measurable_measure_prodMk_left (measurableSet_lt hu measurable_const))
      (measurableSet_singleton _)
  · have he : {ω | ∀ᵐ x ∂μ, U ω x < c} =
        (fun ω => μ (Prod.mk ω ⁻¹' {q | c ≤ u q})) ⁻¹' {0} := by
      ext ω
      change (∀ᵐ x ∂μ, U ω x < c) ↔ μ (Prod.mk ω ⁻¹' {q | c ≤ u q}) = 0
      rw [measure_eq_zero_iff_ae_notMem]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le]
      constructor
      · intro h
        filter_upwards [h, hrep ω] with x hx he
        exact he ▸ hx
      · intro h
        filter_upwards [h, hrep ω] with x hx he
        exact he ▸ hx
    rw [he]
    exact (measurable_measure_prodMk_left (measurableSet_le measurable_const hu))
      (measurableSet_singleton _)
