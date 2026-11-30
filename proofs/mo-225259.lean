import OMAStatements.S_mo_225259

open OMA.S_mo_225259
open scoped BigOperators

open Asymptotics Filter Set
open scoped Topology ContDiff

private theorem power_le_at_zero (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) :
    (fun t : ℝ => |t| ^ b) =O[𝓝 0] (fun t => |t| ^ a) := by
  apply IsBigO.of_bound 1
  have h : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
    exact (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp))
  filter_upwards [h] with t ht
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht.le ha hab

private theorem power_littleO (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    (fun t : ℝ => |t| ^ b) =o[𝓝 0] (fun t => |t| ^ a) := by
  have h : Tendsto (fun t : ℝ => |t| ^ (b-a)) (𝓝 0) (𝓝 0) := by
    have hcont := continuous_abs.continuousAt.rpow_const (p := b-a)
      (x := (0 : ℝ)) (Or.inr (sub_nonneg.mpr hab.le))
    simpa [Real.zero_rpow (sub_ne_zero.mpr hab.ne')] using hcont.tendsto
  refine IsLittleO.of_isBigOWith fun c hc => IsBigOWith.of_bound ?_
  have hbound := h.eventually_lt tendsto_const_nhds hc
  filter_upwards [hbound] with t ht
  have hsplit : |t| ^ b = |t| ^ (b-a) * |t| ^ a := by
    rw [← Real.rpow_add' (abs_nonneg t)]
    · congr 1
      ring
    · linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    using hsplit.symm ▸ mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg (abs_nonneg t) a)

private theorem taylor_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ)
    (hzero : ∀ j : ℕ, j < n → iteratedDeriv j f 0 = 0) :
    (fun t : ℝ => f t - t ^ n • ((↑(n.factorial) : ℝ)⁻¹ • iteratedDeriv n f 0))
      =o[𝓝 0] (fun t => t ^ n) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) (by exact WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Metric.ball 0 ε
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have hcv : Convex ℝ s := convex_ball _ _
  have hT := taylor_isLittleO hcv (mem_of_mem_nhds hs) (hfu.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr hs] at hT
  simp only [sub_zero] at hT
  apply hT.congr_left
  intro t
  rw [taylor_within_apply, Finset.sum_range_succ]
  have heq (j : ℕ) : iteratedDerivWithin j f s 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_convex hcv (by
      exact ⟨0, mem_interior_iff_mem_nhds.mpr hs⟩))
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (mem_of_mem_nhds hs)
  have hz : (∑ j ∈ Finset.range n, ((↑(j.factorial) : ℝ)⁻¹ * (t - 0) ^ j) • iteratedDerivWithin j f s 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [heq, hzero j (Finset.mem_range.mp hj), smul_zero]
  rw [hz, zero_add, heq, sub_zero, smul_smul, mul_comm ((↑(n.factorial) : ℝ)⁻¹)]

theorem OMA.solution : type_of% @OMA.S_mo_225259.main := by
  intro E _ _ a b k hk ha hb hbase
  let f := a - b
  have hf : ContDiffAt ℝ ∞ f 0 := ha.sub hb
  have heq (j : ℕ) : iteratedDeriv j f 0 = iteratedDeriv j a 0 - iteratedDeriv j b 0 :=
    iteratedDeriv_sub (ha.of_le (WithTop.coe_le_coe.mpr le_top)) (hb.of_le (WithTop.coe_le_coe.mpr le_top))
  let n := ⌊k⌋₊
  have hn : (n : ℝ) ≤ k := Nat.floor_le hk
  have hnext : k < (n + 1 : ℕ) := by simpa [n] using Nat.lt_floor_add_one k
  rw [isLittleO_norm_left]
  have hjet : (∀ j : ℕ, j ≤ n → iteratedDeriv j a 0 = iteratedDeriv j b 0) ↔
      ∀ j : ℕ, j ≤ n → iteratedDeriv j f 0 = 0 := by
    simp only [heq, sub_eq_zero]
  rw [hjet]
  change ((fun t : ℝ => f t) =o[𝓝 0] (fun t => |t| ^ k)) ↔
    ∀ j : ℕ, j ≤ n → iteratedDeriv j f 0 = 0
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      let c : E := (↑(j.factorial) : ℝ)⁻¹ • iteratedDeriv j f 0
      have hjk : (j : ℝ) ≤ k := (Nat.cast_le.mpr hj).trans hn
      have hsmall : (fun t : ℝ => f t) =o[𝓝 0] (fun t => t ^ j) := by
        apply IsLittleO.of_norm_right
        simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_pow] using
          h.trans_isBigO (power_le_at_zero (j : ℝ) k hjk (by positivity))
      have hrem := taylor_remainder f hf j fun l hl => ih l hl (hl.le.trans hj)
      have hcm : (fun t : ℝ => t ^ j • c) =o[𝓝 0] (fun t => t ^ j) :=
        (hsmall.sub hrem).congr_left fun t => by simp [c]
      by_contra hder
      have hc : 0 < ‖c‖ := norm_pos_iff.mpr (smul_ne_zero (by positivity) hder)
      have hbad : ∀ᶠ t : ℝ in 𝓝 0, ‖t ^ j • c‖ ≤ (‖c‖ / 2) * ‖t ^ j‖ :=
        (hcm.forall_isBigOWith (half_pos hc)).bound
      have hneq : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
      obtain ⟨t, ht, htn⟩ := ((hbad.filter_mono nhdsWithin_le_nhds).and hneq).exists
      rw [norm_smul] at ht
      have hnpos := norm_pos_iff.mpr (pow_ne_zero j htn)
      nlinarith
  · intro hz
    let c : E := (↑((n + 1).factorial) : ℝ)⁻¹ • iteratedDeriv (n + 1) f 0
    have hrem := taylor_remainder f hf (n + 1) (fun j hj => hz j (by omega))
    have hp : (fun t : ℝ => t ^ (n + 1)) =o[𝓝 0] (fun t => |t| ^ k) := by
      apply IsLittleO.of_norm_left
      simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_pow] using power_littleO k _ hk hnext
    have hc : (fun t : ℝ => t ^ (n + 1) • c) =O[𝓝 0] (fun t => t ^ (n + 1)) :=
      IsBigO.of_bound ‖c‖ (Eventually.of_forall fun t => by rw [norm_smul, mul_comm])
    have hc := hc.trans_isLittleO hp
    exact ((hrem.trans hp).add hc).congr_left fun t => by simp [c]
