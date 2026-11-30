import OMAStatements.S_mo_471592
import Mathlib

open OMA.S_mo_471592

open Set Filter MeasureTheory Topology

private noncomputable def midpointPoint : ℝ := 1 / 2

private noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) + 1

private noncomputable def shape (n : ℕ) (x : ℝ) : ℝ :=
  (1 + scale n * (x - midpointPoint) ^ 2)⁻¹

private noncomputable def perturb (n : ℕ) (x : ℝ) : ℝ :=
  (2 / scale n) * shape n x

private noncomputable def base (x : ℝ) : ℝ := (x - midpointPoint) ^ 2

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem denom_pos (n : ℕ) (x : ℝ) :
    0 < 1 + scale n * (x - midpointPoint) ^ 2 := by
  have := scale_pos n
  positivity

private theorem shape_pos (n : ℕ) (x : ℝ) : 0 < shape n x :=
  inv_pos.mpr (denom_pos n x)

private theorem shape_le_one (n : ℕ) (x : ℝ) : shape n x ≤ 1 := by
  unfold shape
  apply inv_le_one_of_one_le₀
  linarith [mul_nonneg (scale_pos n).le (sq_nonneg (x - midpointPoint))]

private theorem sq_deriv (x : ℝ) : HasDerivAt base (2 * (x - midpointPoint)) x := by
  have h : HasDerivAt base _ x := ((hasDerivAt_id x).sub_const midpointPoint).pow 2
  convert h using 1 <;> try rfl
  simp

private theorem shape_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (shape n) (-(scale n * (2 * (x - midpointPoint))) * shape n x ^ 2) x := by
  have h := ((sq_deriv x).const_mul (scale n)).const_add 1
  have h' : HasDerivAt (shape n) _ x := h.inv (denom_pos n x).ne'
  convert h' using 1 <;> try rfl
  unfold shape base
  rw [inv_pow]
  ring

private theorem perturb_deriv (n : ℕ) :
    deriv (perturb n) = fun x => -4 * (x - midpointPoint) * shape n x ^ 2 := by
  funext x
  have h : HasDerivAt (perturb n) _ x := (shape_deriv n x).const_mul (2 / scale n)
  rw [h.deriv]
  field_simp [(scale_pos n).ne']
  <;> ring

private theorem perturb_deriv₂ (n : ℕ) :
    deriv (deriv (perturb n)) = fun x => 12 * shape n x ^ 2 - 16 * shape n x ^ 3 := by
  rw [perturb_deriv]
  funext x
  have h₁ := ((hasDerivAt_id x).sub_const midpointPoint).const_mul (-4 : ℝ)
  have h : HasDerivAt (fun y => -4 * (y - midpointPoint) * shape n y ^ 2) _ x :=
    h₁.mul ((shape_deriv n x).pow 2)
  rw [h.deriv]
  simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  unfold shape
  field_simp [(denom_pos n x).ne']
  <;> ring

private theorem base_deriv : deriv base = fun x => 2 * (x - midpointPoint) :=
  funext fun x => (sq_deriv x).deriv

private theorem base_deriv₂ : deriv (deriv base) = fun _ => 2 := by
  rw [base_deriv]
  funext x
  simpa using (((hasDerivAt_id x).sub_const midpointPoint).const_mul (2 : ℝ)).deriv

private theorem contDiff_perturb (n : ℕ) : ContDiff ℝ 2 (perturb n) := by
  unfold perturb shape
  apply ContDiff.mul contDiff_const
  exact (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => 1 + scale n * (x - midpointPoint) ^ 2)).inv
    (fun x => (denom_pos n x).ne')

private theorem scale_top : Tendsto scale atTop atTop := by
  exact (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private theorem shape_tendsto {x : ℝ} (hx : x ≠ midpointPoint) :
    Tendsto (fun n => shape n x) atTop (𝓝 0) := by
  have hp : 0 < (x - midpointPoint) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have h₁ : Tendsto (fun n => scale n * (x - midpointPoint) ^ 2) atTop atTop :=
    scale_top.atTop_mul_const hp
  have h₂ : Tendsto (fun n => 1 + scale n * (x - midpointPoint) ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop _ h₁
  exact tendsto_inv_atTop_zero.comp h₂

private theorem integral_sq_tendsto_zero (F : ℕ → ℝ → ℝ) (hF : ∀ n, Continuous (F n))
    (hbd : ∀ n x, x ∈ interval → ‖F n x‖ ≤ 32)
    (hlim : ∀ x, x ≠ midpointPoint → Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in interval, (F n x) ^ 2) atTop (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict interval
  have : IsFiniteMeasure μ := ⟨by simp [μ, interval]⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => (F n x) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => 32 ^ 2)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => (F n x) ^ 2) μ :=
    ((hF n).pow _).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x ^ 2‖ ≤ (32 : ℝ) ^ 2 := by
    filter_upwards [ae_restrict_mem (s := interval) measurableSet_Icc] with x hx
    rw [norm_pow]
    gcongr
    exact hbd n x hx
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x ^ 2) atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂μ, x ≠ midpointPoint := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [hne] with x hx
    simpa using (hlim x hx).pow 2
  simpa [μ] using h hm (integrable_const _) hb ht

theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  let f := base
  let g (n : ℕ) (x : ℝ) := base x + perturb n x
  have hf : ContDiff ℝ 2 base := by unfold base; fun_prop
  have hD (n : ℕ) : deriv (g n) = deriv base + deriv (perturb n) := by
    funext x
    exact ((sq_deriv x).add ((contDiff_perturb n).differentiable (by norm_num) x).hasDerivAt).deriv
      |>.trans (by simp [base_deriv])
  have hDD (n : ℕ) : deriv (deriv (g n)) = deriv (deriv base) + deriv (deriv (perturb n)) := by
    rw [hD]
    funext x
    exact deriv_add (show DifferentiableAt ℝ (deriv base) x by
      rw [base_deriv]
      fun_prop) (show DifferentiableAt ℝ (deriv (perturb n)) x by
      rw [perturb_deriv]
      exact (((hasDerivAt_id x).sub_const midpointPoint).const_mul (-4 : ℝ) |>.mul
        ((shape_deriv n x).pow 2)).differentiableAt)
  have hg0 (n : ℕ) (x : ℝ) : g n x - base x = perturb n x := by dsimp [g]; ring
  have hg1 (n : ℕ) (x : ℝ) : deriv (g n) x - deriv base x =
      -4 * (x - midpointPoint) * shape n x ^ 2 := by rw [hD, perturb_deriv]; simp
  have hg2 (n : ℕ) (x : ℝ) : deriv (deriv (g n)) x - deriv (deriv base) x =
      12 * shape n x ^ 2 - 16 * shape n x ^ 3 := by rw [hDD, perturb_deriv₂]; simp
  have hc : midpointPoint ∈ Ioo (0 : ℝ) 1 := by norm_num [midpointPoint]
  have hscale (n : ℕ) : 1 ≤ scale n := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound (n : ℕ) (x : ℝ) (k : ℕ) : shape n x ^ k ≤ 1 :=
    pow_le_one₀ (shape_pos n x).le (shape_le_one n x)
  have hb (n : ℕ) : Continuous (shape n) := by
    unfold shape
    exact (by fun_prop : Continuous (fun x : ℝ => 1 + scale n * (x - midpointPoint) ^ 2)).inv₀
      (fun x => (denom_pos n x).ne')
  refine ⟨f, g, fun n => g n midpointPoint, 0, hf, fun n => hf.add (contDiff_perturb n), ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ _
    rw [show deriv (deriv f) x = 2 from congrFun base_deriv₂ x]
    norm_num
  · intro k hk
    interval_cases k
    · simp only [iteratedDeriv_zero, f, hg0]
      apply integral_sq_tendsto_zero _ (fun n => (contDiff_perturb n).continuous)
      · intro n x _
        rw [Real.norm_of_nonneg (by unfold perturb; have := scale_pos n; have := shape_pos n x; positivity)]
        unfold perturb
        have he : 2 / scale n ≤ 2 := (div_le_iff₀ (scale_pos n)).2 (by linarith [hscale n])
        linarith [mul_le_of_le_one_right (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (scale_pos n).le) (shape_le_one n x)]
      · intro x hx
        have ht := (tendsto_inv_atTop_zero.comp scale_top).const_mul (2 : ℝ)
        simpa only [perturb, div_eq_mul_inv, mul_zero, Function.comp_def] using ht.mul (shape_tendsto hx)
    · simp only [iteratedDeriv_one, f, hg1]
      apply integral_sq_tendsto_zero _ (fun n => by fun_prop)
      · intro n x hx
        have hq : |x - midpointPoint| ≤ 1 := by
          rw [abs_le]
          rcases hx with ⟨h₀, h₁⟩
          norm_num [midpointPoint] at *
          constructor <;> linarith
        simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow,
          abs_of_pos (shape_pos n x)]
        nlinarith [mul_le_mul hq (hbound n x 2) (by positivity) (by norm_num : (0 : ℝ) ≤ 1)]
      · intro x hx
        simpa using (shape_tendsto hx).pow 2 |>.const_mul (-4 * (x - midpointPoint))
    · change Tendsto (fun n => ∫ x in interval,
          (iteratedDeriv 2 (g n) x - iteratedDeriv 2 base x) ^ 2) atTop (𝓝 0)
      simp only [show ∀ F : ℝ → ℝ, iteratedDeriv 2 F = deriv (deriv F) from
        fun F => (iteratedDeriv_succ (n := 1)).trans (congrArg deriv iteratedDeriv_one), hg2]
      apply integral_sq_tendsto_zero _ (fun n => by fun_prop)
      · intro n x _
        apply (norm_sub_le _ _).trans
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), abs_pow, abs_of_pos (shape_pos n x)]
        linarith [hbound n x 2, hbound n x 3]
      · intro x hx
        simpa using (((shape_tendsto hx).pow 2).const_mul 12).sub
          (((shape_tendsto hx).pow 3).const_mul 16)
  · intro n
    refine ⟨midpointPoint, ⟨hc, ?_, ?_⟩, rfl⟩
    · rw [hD, base_deriv, perturb_deriv]
      simp
    · rw [hDD, base_deriv₂, perturb_deriv₂]
      norm_num [shape]
  · have ht := (tendsto_inv_atTop_zero.comp scale_top).const_mul (2 : ℝ)
    simpa [g, base, perturb, shape, div_eq_mul_inv, Function.comp_def] using ht
  · have he : indexOneValues f = ∅ := by
      ext x
      simp [indexOneValues, f, base_deriv₂]
    simp [he]
