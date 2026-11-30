import OMAStatements.S_mo_62582


open Filter OMA.S_mo_62582
open scoped Topology

private noncomputable def t (k : ℝ) : ℝ := u k / v k

private noncomputable def d (k : ℝ) : ℝ := Real.sqrt 2 + t k ^ 3

private noncomputable def g (k : ℝ) : ℝ := (Real.sqrt 2 + t k) / d k

private theorem normalized_equations (k : ℝ) (hk : 1 < k) :
    radius k = k + (u k) ^ 2 * g k / k ∧
    value k = k * d k / (u k) ^ 3 := by
  have hk₀ : 0 < k := by linarith
  have hu : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hv : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have hd : 0 < d k := by unfold d t; positivity
  have ht : 0 < Real.sqrt 2 + t k := by unfold t; positivity
  have hr : radius k = k + (u k) ^ 2 * g k / k := by
    unfold radius g d t
    field_simp <;> ring
  refine ⟨hr, ?_⟩
  rw [value, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, hr]
  change (Real.sqrt 2 / u k + 1 / v k) / (k + (u k) ^ 2 * g k / k - k) =
    k * d k / (u k) ^ 3
  have hg : g k ≠ 0 := div_ne_zero ht.ne' hd.ne'
  rw [add_sub_cancel_left]
  unfold g d t at *
  field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := by
  constructor
  · let h (k : ℝ) := 1 / (k + 1) + g k / k
    have hh : ContinuousAt h 1 := by
      unfold h g d t u v
      fun_prop (disch := norm_num)
    have hh1 : h 1 = 3 / 2 := by
      unfold h g d t u v
      norm_num [div_self (by positivity : Real.sqrt (2 : ℝ) ≠ 0)]
    have hlim : Tendsto (fun k => k * d k * h k * Real.sqrt (h k)) (𝓝[>] 1)
        (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
      have hd₁ : d 1 = Real.sqrt 2 := by norm_num [d, t, u, v]
      have hd : ContinuousAt d 1 := by unfold d t u v; fun_prop (disch := norm_num)
      have hc : ContinuousAt (fun k : ℝ => k * d k * h k * Real.sqrt (h k)) 1 := by fun_prop
      simpa only [hd₁, hh1, one_mul] using hc.continuousWithinAt.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : 1 < k := hk
    have hu : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
    have hu2 : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    obtain ⟨hr, hf⟩ := normalized_equations k hk'
    have hrad : radius k - 1 = (u k) ^ 2 * h k := by
      rw [hr]
      unfold h
      rw [mul_add, hu2]
      field_simp
      <;> ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le, hf]
    field_simp <;> ring
  · let A (z : ℝ) := Real.sqrt (1 - z ^ 2)
    let B (z : ℝ) := Real.sqrt (2 - z ^ 2)
    let T (z : ℝ) := A z / B z
    let D (z : ℝ) := Real.sqrt 2 + T z ^ 3
    let G (z : ℝ) := (Real.sqrt 2 + T z) / D z
    let H (z : ℝ) := D z / (A z) ^ 3 * (1 + (A z) ^ 2 * G z) ^ 2
    have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs₀ : 0 < Real.sqrt (2 : ℝ) := by positivity
    have hd₀ : D 0 ≠ 0 := by unfold D T A B; positivity
    have hH : ContinuousAt H 0 := by
      unfold H G
      have hA : ContinuousAt A 0 := by unfold A; fun_prop
      have hD : ContinuousAt D 0 := by unfold D T; fun_prop (disch := norm_num [B, hs₀.ne'])
      have hT : ContinuousAt T 0 := by unfold T; fun_prop (disch := norm_num [B, hs₀.ne'])
      fun_prop (disch := first | exact hd₀ | norm_num [A])
    have ha0 : A 0 = 1 := by norm_num [A]
    have hb0 : B 0 = Real.sqrt 2 := by norm_num [B]
    have ht0 : T 0 = 1 / Real.sqrt 2 := by unfold T; rw [ha0, hb0]
    have hd0 : D 0 = 5 / (2 * Real.sqrt 2) := by
      unfold D
      rw [ht0]
      field_simp
      nlinarith [congrArg (fun x : ℝ => x ^ 2) hs]
    have hg0 : G 0 = 6 / 5 := by
      unfold G
      rw [ht0, hd0]
      field_simp
      nlinarith
    have hconst : H 0 = 121 / (10 * Real.sqrt 2) := by
      unfold H
      rw [ha0, hd0, hg0]
      field_simp <;> ring
    have hlim : Tendsto (fun k : ℝ => H k⁻¹) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
      rw [← hconst]
      exact hH.tendsto.comp tendsto_inv_atTop_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
    have hk₀ : 0 < k := by linarith
    have hAeq : u k = k * A k⁻¹ := by
      unfold u A
      have harg : k ^ 2 - 1 = k ^ 2 * (1 - (k⁻¹) ^ 2) := by
        field_simp <;> ring
      rw [harg, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk₀.le]
    have hBeq : v k = k * B k⁻¹ := by
      unfold v B
      have harg : 2 * k ^ 2 - 1 = k ^ 2 * (2 - (k⁻¹) ^ 2) := by
        field_simp <;> ring
      rw [harg, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk₀.le]
    have ht : t k = T k⁻¹ := by
      unfold t T
      rw [hAeq, hBeq, mul_div_mul_left _ _ hk₀.ne']
    have hd : d k = D k⁻¹ := by simp only [d, D, ht]
    have hg : g k = G k⁻¹ := by simp only [g, G, ht, hd]
    obtain ⟨hr, hf⟩ := normalized_equations k hk
    rw [hr, hf, hAeq, hd, hg]
    unfold H
    have ha : A k⁻¹ ≠ 0 := by
      have hh : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
      exact fun he => (ne_of_gt hh) (by simp [hAeq, he])
    field_simp <;> ring
