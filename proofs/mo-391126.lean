import OMAStatements.S_mo_391126

open Set Filter
open scoped Topology

private noncomputable def oscillatingPrimitive (a x : ℝ) : ℝ := x ^ 2 * Real.sin (a / x)

private noncomputable def velocity (a x : ℝ) : ℝ :=
  if x = 0 then 0 else 2 * x * Real.sin (a / x) - a * Real.cos (a / x)

private theorem oscillatingPrimitive_deriv (a x : ℝ) :
    HasDerivAt (oscillatingPrimitive a) (velocity a x) x := by
  by_cases hx : x = 0
  · subst x
    rw [velocity, if_pos rfl, hasDerivAt_iff_tendsto_slope_zero]
    apply squeeze_zero_norm' (a := fun t : ℝ => |t|)
    · filter_upwards with t
      simp only [zero_add, oscillatingPrimitive, zero_pow (by decide : 2 ≠ 0),
        zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      rw [show t⁻¹ * (t ^ 2 * Real.sin (a / t)) = t * Real.sin (a / t) by
        by_cases ht : t = 0
        · simp [ht]
        · field_simp]
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a / t)) (abs_nonneg t)
    · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  · have hsin := (Real.hasDerivAt_sin (a / x)).comp x
      (((hasDerivAt_id x).inv hx).const_mul a)
    have h := ((hasDerivAt_id x).pow 2).mul hsin
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, id_eq, Function.comp_apply, Pi.pow_apply] at h
    change HasDerivAt (oscillatingPrimitive a)
      (2 * x * 1 * Real.sin (a / x) + x ^ 2 * (Real.cos (a / x) * (a * (-1 / x ^ 2)))) x at h
    rw [velocity, if_neg hx]
    convert h using 1
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := by
  let F := oscillatingPrimitive 1
  let f := velocity 1
  let k : ℝ → ℝ := fun x => x + F x / 4
  have hk (x : ℝ) : HasDerivAt k (1 + f x / 4) x :=
    (hasDerivAt_id x).add ((oscillatingPrimitive_deriv 1 x).div_const 4)
  have hF (x : ℝ) : |F x| ≤ |x| := by
    by_cases hx : x = 0
    · simp [F, oscillatingPrimitive, hx]
    · calc
        |F x| = |x| ^ 2 * |Real.sin (1 / x)| := by
          simp [F, oscillatingPrimitive, abs_mul, abs_pow]
        _ ≤ |x| ^ 2 * |1 / x| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (sq_nonneg _)
        _ = |x| := by
          rw [abs_div, abs_one]
          field_simp [abs_ne_zero.mpr hx]
  have hfpos (x : ℝ) : 0 < 1 + f x / 4 := by
    by_cases hx : x = 0
    · norm_num [f, velocity, hx]
    · have hb : |x * Real.sin (1 / x)| ≤ 1 := by
        rw [abs_mul]
        calc
          _ ≤ |x| * |1 / x| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
          _ = 1 := by rw [abs_div, abs_one]; field_simp [abs_ne_zero.mpr hx]
      have hc := Real.cos_le_one (1 / x)
      have hl := (abs_le.mp hb).1
      change 0 < 1 + velocity 1 x / 4
      rw [velocity, if_neg hx]
      linarith
  have hmono : StrictMono k := strictMono_of_hasDerivAt_pos hk hfpos
  have hsur : Function.Surjective k := by
    intro y
    let a := 2 * |y| + 1
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hlo : k (-a) ≤ y := by
      have hb := (abs_le.mp (hF (-a))).2
      rw [abs_neg, abs_of_nonneg ha] at hb
      dsimp [k, a] at *
      linarith [neg_abs_le y]
    have hhi : y ≤ k a := by
      have hb := (abs_le.mp (hF a)).1
      rw [abs_of_nonneg ha] at hb
      dsimp [k, a] at *
      linarith [le_abs_self y]
    obtain ⟨x, _, hx⟩ := (intermediate_value_Icc (by linarith : -a ≤ a)
      (fun x _ => (hk x).continuousAt.continuousWithinAt)) ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective k hsur
  refine ⟨f, F, e.toHomeomorph.symm, oscillatingPrimitive_deriv 1, ?_⟩
  rintro ⟨G, hG⟩
  have hgk (x : ℝ) : HasDerivAt (fun y => G (k y)) (f x * (1 + f x / 4)) x := by
    have hh := (hG (k x)).comp x (hk x)
    have he : e.toHomeomorph.symm (k x) = x := e.symm_apply_apply x
    rw [he] at hh
    exact hh
  let H : ℝ → ℝ := fun x => G (k x) - F x + oscillatingPrimitive 2 x / 16 - x / 32
  have hH (x : ℝ) :
      HasDerivAt H (f x ^ 2 / 4 + velocity 2 x / 16 - 1 / 32) x := by
    have hh := (((hgk x).sub (oscillatingPrimitive_deriv 1 x)).add
      ((oscillatingPrimitive_deriv 2 x).div_const 16)).sub ((hasDerivAt_id x).div_const 32)
    change HasDerivAt H
      (f x * (1 + f x / 4) - f x + velocity 2 x / 16 - 1 / 32) x at hh
    convert hh using 1
    ring
  have hmon : MonotoneOn H (Icc 0 (1 / 32)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hH x).continuousAt.continuousWithinAt)
      (fun x _ => (hH x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    rw [(hH x).deriv]
    change 0 ≤ velocity 1 x ^ 2 / 4 + velocity 2 x / 16 - 1 / 32
    simp only [velocity, if_neg hx0, one_mul, show 2 / x = 2 * (1 / x) by ring]
    rw [Real.cos_two_mul]
    have hprod : Real.sin (1 / x) * Real.cos (1 / x) ≤ 1 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsin := (abs_le.mp (Real.abs_sin_le_one (2 * (1 / x)))).1
    have hc := mul_nonneg hx.1.le (sub_nonneg.mpr hprod)
    have hs := mul_nonneg hx.1.le (by linarith : 0 ≤ Real.sin (2 * (1 / x)) + 1)
    nlinarith [sq_nonneg (x * Real.sin (1 / x)), hx.2]
  have hacc : AccPt (0 : ℝ) (𝓟 (Icc 0 (1 / 32))) := by
    rw [← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc (by norm_num) 0 (by norm_num)
  have hz := (hH 0).hasDerivWithinAt.nonneg_of_monotoneOn hacc hmon
  norm_num [f, velocity] at hz
