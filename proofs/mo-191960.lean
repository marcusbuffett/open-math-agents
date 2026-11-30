import OMAStatements.S_mo_191960

open OMA.S_mo_191960 Filter
open scoped Topology

private theorem bounded {S : Type} [Fintype S] {P : S → S → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    {w : S → ℝ} {C : ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ C) :
    ∀ t i, 0 ≤ (step P)^[t] w i ∧ (step P)^[t] w i ≤ C := by
  intro t
  induction t with
  | zero => exact hw
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hp i j) (ih j).1), ?_⟩
    calc
      step P ((step P)^[t] w) i ≤ ∑ j, P i j * C :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hp i j)
      _ = C := by rw [← Finset.sum_mul, hs i, one_mul]

private noncomputable def discount (g : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, g n * r ^ n

private theorem weighted_sum {g : ℕ → ℝ} {C r : ℝ}
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ C) (hr : r ∈ Set.Ioo 0 1) :
    Summable (fun n => g n * r ^ n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hg n).1 (pow_nonneg hr.1.le _))
    (fun n => mul_le_mul_of_nonneg_right (hg n).2 (pow_nonneg hr.1.le _))
  exact (summable_geometric_of_lt_one hr.1.le hr.2).mul_left C

private theorem discount_limit {g : ℕ → ℝ} {C a : ℝ}
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ C) (ha : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun r => (1 - r) * discount g r) (𝓝[<] 1) (𝓝 a) := by
  let d : ℕ → ℝ := fun n => g (n + 1) - g n
  have ht (n : ℕ) : ∑ i ∈ Finset.range n, d i = g n - g 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [d]; ring
  have h := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (show Tendsto (fun n => ∑ i ∈ Finset.range n, d i) atTop (𝓝 (a - g 0)) by
      simpa only [ht] using ha.sub tendsto_const_nhds)
  have h' : Tendsto (fun r => g 0 + r * discount d r) (𝓝[<] 1) (𝓝 a) := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa [discount] using (tendsto_const_nhds (x := g 0)).add (hr.mul h)
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  have h0 := weighted_sum hg ⟨hr', hr⟩
  have h1 := weighted_sum (fun n => hg (n + 1)) ⟨hr', hr⟩
  have h2 : discount g r = g 0 + r * discount (fun n => g (n + 1)) r := by
    rw [discount, h0.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, discount, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  have h3 : discount d r = discount (fun n => g (n + 1)) r - discount g r := by
    simpa only [discount, d, sub_mul] using h1.tsum_sub h0
  rw [h3]
  linarith only [h2]

private theorem bellman {S : Type} [Fintype S] {P : S → S → ℝ} {w : S → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) {C : ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ C) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (i : S) :
    discount (fun n => (step P)^[n] w i) r =
      w i + r * step P (fun j => discount (fun n => (step P)^[n] w j) r) i := by
  have h (j : S) := weighted_sum (fun n => bounded hp hs hw n j) hr
  rw [discount, (h i).tsum_eq_zero_add]
  simp only [Function.iterate_zero_apply, pow_zero, mul_one, Function.iterate_succ_apply']
  congr 1
  simp only [step, discount]
  have ht : (∑ j, P i j * ∑' k, (step P)^[k] w j * r ^ k) =
      ∑' k, ∑ j, P i j * ((step P)^[k] w j * r ^ k) := by
    simp_rw [← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun j _ => (h j).mul_left _)).symm
  rw [ht, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem transition_merge {S : Type} [Fintype S] [DecidableEq S]
    (P : S → S → ℝ) (q s : S) (f : S → ℝ) (i : S) :
    step (merged P q s) f i = step P (f ∘ redirect q s) (redirect q s i) := by
  classical
  simp only [step, merged, Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp

private theorem merge_value {S : Type} [Fintype S] [DecidableEq S]
    (P : S → S → ℝ) (w : S → ℕ) (q s x : S) (hqs : q ≠ s)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hcomp : discount (after P w id s) r ≤ discount (after P w id q) r) :
    discount (after (merged P q s) w (redirect q s) x) r ≤ discount (after P w id x) r := by
  classical
  let f : S → ℝ := fun i => discount (after P w id i) r
  let g : S → ℝ := fun i => discount (fun n =>
    (step (merged P q s))^[n] (fun j => (w (redirect q s j) : ℝ)) i) r
  let d := redirect q s
  have fd (j : S) : f (d j) ≤ f j := by
    by_cases hj : j = q
    · subst j; simpa [d, redirect, f] using hcomp
    · simp [d, redirect, hj]
  have hp' (i j : S) : 0 ≤ merged P q s i j :=
    Finset.sum_nonneg fun k _ => by split <;> first | exact hp _ _ | exact le_rfl
  have hs' (i : S) : ∑ j, merged P q s i j = 1 := by
    simpa only [step, mul_one] using
      (transition_merge P q s (fun _ => 1) i).trans (by simpa [step] using hs (d i))
  let C : ℝ := (∑ j, (w j : ℝ))
  have hw (j : S) : 0 ≤ (w j : ℝ) ∧ (w j : ℝ) ≤ C :=
    ⟨Nat.cast_nonneg _, Finset.single_le_sum (fun k _ => Nat.cast_nonneg (w k)) (Finset.mem_univ j)⟩
  have hf (i : S) : f i = w i + r * step P f i := bellman hp hs hw hr i
  have hg (i : S) : g i = w (d i) + r * step P (g ∘ d) (d i) :=
    (bellman hp' hs' (fun j => hw (d j)) hr i).trans (by rw [transition_merge])
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => g i - f (d i))
    (Finset.univ_nonempty_iff.mpr ⟨x⟩)
  let m := g i - f (d i)
  have hm (j : S) : g j - f (d j) ≤ m := hi j (Finset.mem_univ j)
  have hsum : step P (g ∘ d) (d i) ≤ step P f (d i) + m := by
    calc
      step P (g ∘ d) (d i) ≤ ∑ j, P (d i) j * (f j + m) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by dsimp [Function.comp_def]; linarith [hm (d j), fd (d j), fd j]) (hp _ _)
      _ = _ := by simp [step, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  have hmi : m ≤ r * m := by
    have hh := mul_le_mul_of_nonneg_left hsum hr.1.le
    calc
      m = r * step P (g ∘ d) (d i) - r * step P f (d i) := by
        dsimp [m]
        rw [hg i, hf (d i)]
        ring
      _ ≤ r * m := by linarith only [hh]
  have hm0 : m ≤ 0 := by by_contra! h; nlinarith [mul_pos h (sub_pos.mpr hr.2)]
  have hdx : d (d x) = d x := by
    by_cases h : x = q
    · subst x; simp [d, redirect, hqs.symm]
    · simp [d, redirect, h]
  change g (d x) ≤ f x
  have hh := hm (d x)
  rw [hdx] at hh
  linarith [fd x]

theorem OMA.solution : type_of% @OMA.S_mo_191960.main := by
  intro S _ _ P w q s x a b c hp hs hqs ha hb hc
  let C : ℝ := ∑ j, (w j : ℝ)
  have hw (j : S) : 0 ≤ (w j : ℝ) ∧ (w j : ℝ) ≤ C :=
    ⟨Nat.cast_nonneg _, Finset.single_le_sum (fun k _ => Nat.cast_nonneg (w k)) (Finset.mem_univ j)⟩
  have hbnd (u v : S) (n : ℕ) : 0 ≤ after (merged P u v) w (redirect u v) x n ∧
      after (merged P u v) w (redirect u v) x n ≤ C := by
    apply bounded (C := C) _ _ (fun j => hw (redirect u v j)) n
    · intro i j
      exact Finset.sum_nonneg fun k _ => by split <;> first | exact hp _ _ | exact le_rfl
    · intro i
      simpa only [step, mul_one] using
        (transition_merge P u v (fun _ => 1) i).trans (by simpa [step] using hs (redirect u v i))
  have ha' := discount_limit (fun n => bounded hp hs hw n x) ha
  have hb' := discount_limit (hbnd q s) hb
  have hc' := discount_limit (hbnd s q) hc
  by_contra! h
  have hbgt := ha'.eventually_lt hb' h.1
  have hcgt := ha'.eventually_lt hc' h.2
  have bad : ∀ᶠ r : ℝ in 𝓝[<] 1, False := by
    filter_upwards [hbgt, hcgt, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hbr hcr hr hr0
    rcases le_total (discount (after P w id s) r) (discount (after P w id q) r) with hle | hle
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
        (merge_value P w q s x hqs hp hs ⟨hr0, hr⟩ hle) (sub_nonneg.mpr hr.le))) hbr
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
        (merge_value P w s q x hqs.symm hp hs ⟨hr0, hr⟩ hle) (sub_nonneg.mpr hr.le))) hcr
  exact bad.exists.choose_spec
