import OMAStatements.S_mo_297380

open MeasureTheory Set OMA.S_mo_297380

theorem OMA.solution : type_of% @OMA.S_mo_297380.main := by
  intro Ω m μ hμ F ε hε _ hpos hsmall β x y hβ hβ₁ hx hy
  obtain ⟨C, hC, hsmall⟩ := hsmall
  let X := path ε β x
  let Y := path ε β y
  have hp (z : ℝ) (n : ℕ) : @Measurable Ω ℝ (F n) _ (path ε β z n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_const.mul (ih.mono (F.mono (Nat.le_succ n)) le_rfl)).add (hε (n + 1))
  have hdiff (n : ℕ) (ω : Ω) : X n ω - Y n ω = β ^ n * (x - y) := by
    induction n with
    | zero => simp [X, Y, path]
    | succ n ih =>
      change β * X n ω + ε (n + 1) ω - (β * Y n ω + ε (n + 1) ω) = _
      rw [show β * X n ω + ε (n + 1) ω - (β * Y n ω + ε (n + 1) ω) =
        β * (X n ω - Y n ω) by ring, ih, pow_succ]
      ring
  let P : ℕ → Set Ω := Nat.rec univ fun n s => s ∩ {ω | 0 ≤ ε (n + 1) ω}
  have hP (n : ℕ) : @MeasurableSet Ω (F n) (P n) ∧ 0 < μ (P n) := by
    induction n with
    | zero => exact ⟨MeasurableSet.univ, by simp [P]⟩
    | succ n ih =>
      exact ⟨((F.mono (Nat.le_succ n)) _ ih.1).inter
        (measurableSet_le measurable_const (hε (n + 1))), hpos n (P n) ih.1 ih.2⟩
  have hPm (n : ℕ) : P (n + 1) ⊆ P n := inter_subset_left
  have hPX (z : ℝ) (hz : 0 < z) (n : ℕ) :
      ∀ ω ∈ P n, 0 < path ε β z n ω := by
    induction n with
    | zero => intro ω _; exact hz
    | succ n ih =>
      intro ω hω
      exact add_pos_of_pos_of_nonneg (mul_pos hβ (ih ω hω.1)) hω.2
  have ht : Filter.Tendsto (fun n : ℕ => β ^ n * (C * |x - y| / (1 - β)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ₁).mul_const
      (C * |x - y| / (1 - β))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let s := P N
  let A (n : ℕ) := {ω | ¬ (0 < X (n + 1) ω ↔ 0 < Y (n + 1) ω)}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have hxM : Measurable (X (n + 1)) := (hp x (n + 1)).mono (F.le _) le_rfl
    have hyM : Measurable (Y (n + 1)) := (hp y (n + 1)).mono (F.le _) le_rfl
    have heq : A n = ({ω | 0 < X (n + 1) ω} \ {ω | 0 < Y (n + 1) ω}) ∪
        ({ω | 0 < Y (n + 1) ω} \ {ω | 0 < X (n + 1) ω}) := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_union, mem_sdiff]
      tauto
    rw [heq]
    have hxS := measurableSet_lt (measurable_const (a := (0 : ℝ))) hxM
    have hyS := measurableSet_lt (measurable_const (a := (0 : ℝ))) hyM
    exact (hxS.diff hyS).union (hyS.diff hxS)
  have hbound (n : ℕ) (hn : N ≤ n) :
      μ (s ∩ A n) ≤ ENNReal.ofReal (C * (β ^ (n + 1) * |x - y|)) * μ s := by
    let u (ω : Ω) := -(β * X n ω)
    let v (ω : Ω) := -(β * Y n ω)
    have hu : @Measurable Ω ℝ (F n) _ u := (measurable_const.mul (hp x n)).neg
    have hv : @Measurable Ω ℝ (F n) _ v := (measurable_const.mul (hp y n)).neg
    refine (measure_mono (t := s ∩ {ω | min (u ω) (v ω) < ε (n + 1) ω ∧
      ε (n + 1) ω ≤ max (u ω) (v ω)}) ?_).trans ?_
    · intro ω hω
      refine ⟨hω.1, ?_⟩
      have hm : ¬ (u ω < ε (n + 1) ω ↔ v ω < ε (n + 1) ω) := by
        have hux : u ω < ε (n + 1) ω ↔ 0 < X (n + 1) ω := by
          change -(β * X n ω) < ε (n + 1) ω ↔ 0 < β * X n ω + ε (n + 1) ω
          constructor <;> intro h <;> linarith
        have hvy : v ω < ε (n + 1) ω ↔ 0 < Y (n + 1) ω := by
          change -(β * Y n ω) < ε (n + 1) ω ↔ 0 < β * Y n ω + ε (n + 1) ω
          constructor <;> intro h <;> linarith
        rw [hux, hvy]
        exact hω.2
      change min (u ω) (v ω) < ε (n + 1) ω ∧ ε (n + 1) ω ≤ max (u ω) (v ω)
      rcases le_total (u ω) (v ω) with h | h
      · rw [min_eq_left h, max_eq_right h]
        constructor <;> by_contra! hf <;> exact hm ⟨by intro hp; linarith, by intro hp; linarith⟩
      · rw [min_eq_right h, max_eq_left h]
        constructor <;> by_contra! hf <;> exact hm ⟨by intro hp; linarith, by intro hp; linarith⟩
    · refine hsmall n s _ _ _ (F.mono hn _ (hP N).1) (hu.min hv) (hu.max hv) ?_
      intro ω
      have huv : v ω - u ω = β ^ (n + 1) * (x - y) := by
        simp only [u, v]
        calc
          -(β * Y n ω) - -(β * X n ω) = β * (X n ω - Y n ω) := by ring
          _ = _ := by rw [hdiff, pow_succ]; ring
      rw [max_sub_min_eq_abs, huv, abs_mul, abs_of_nonneg (pow_nonneg hβ.le _)]
  let B := ⋃ i : ℕ, s ∩ A (N + i)
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion fun i => (F.le N _ (hP N).1).inter (hA (N + i))
  have hBlt : μ B < μ s := by
    let a := C * (β ^ (N + 1) * |x - y|)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hgeom : Summable (fun i : ℕ => a * β ^ i) :=
      (summable_geometric_of_lt_one hβ.le hβ₁).mul_left _
    have hsum : (∑' i : ℕ, ENNReal.ofReal (a * β ^ i)) < 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom, tsum_mul_left,
        tsum_geometric_of_lt_one hβ.le hβ₁]
      apply (ENNReal.ofReal_lt_one).2
      have hle : a * (1 - β)⁻¹ ≤ β ^ N * (C * |x - y| / (1 - β)) := by
        dsimp [a]
        rw [pow_succ]
        have hp : β ^ N * β ≤ β ^ N := by
          simpa using mul_le_mul_of_nonneg_left hβ₁.le (pow_nonneg hβ.le N)
        rw [show C * (β ^ N * β * |x - y|) * (1 - β)⁻¹ =
          (β ^ N * β) * (C * |x - y| / (1 - β)) by ring]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      exact hle.trans_lt (hN N le_rfl)
    calc
      μ B ≤ ∑' i : ℕ, μ (s ∩ A (N + i)) := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (a * β ^ i) * μ s := by
        apply ENNReal.tsum_le_tsum
        intro i
        have heq : C * (β ^ (N + i + 1) * |x - y|) = a * β ^ i := by
          rw [show N + i + 1 = (N + 1) + i by omega, pow_add]
          dsimp [a]
          ring
        simpa only [heq] using hbound (N + i) (by omega)
      _ < μ s := by
        rw [ENNReal.tsum_mul_right]
        simpa [mul_comm] using
          ENNReal.mul_lt_mul_right (ne_of_gt (hP N).2) (measure_ne_top μ s) hsum
  have hsub : s \ B ⊆ {ω | ∀ n, 0 < X n ω ↔ 0 < Y n ω} := by
    intro ω hω n
    by_cases hn : n ≤ N
    · have hpn := (antitone_nat_of_succ_le hPm hn) hω.1
      exact iff_of_true (hPX x hx n ω hpn) (hPX y hy n ω hpn)
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, n = N + i + 1 := ⟨n - N - 1, by omega⟩
      subst n
      by_contra hb
      exact hω.2 (Set.mem_iUnion.2 ⟨i, hω.1, hb⟩)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_sdiff (show B ⊆ s by
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    exact hi.1) hB.nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_pos_of_lt hBlt
