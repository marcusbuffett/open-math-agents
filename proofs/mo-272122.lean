import OMAStatements.S_mo_272122

open OMA.S_mo_272122
open scoped BigOperators

open MeasureTheory Set
open scoped ENNReal

private theorem interval_eLpNorm (a b c s : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hab : a ≤ b) :
    eLpNorm ((Icc a b).indicator fun _ => c) (ENNReal.ofReal s) volume =
      ENNReal.ofReal (c * (b - a) ^ (1 / s)) := by
  rw [eLpNorm_indicator_const measurableSet_Icc
    (by exact (ENNReal.ofReal_pos.mpr hs).ne') ENNReal.ofReal_ne_top,
    Real.volume_Icc, ENNReal.toReal_ofReal hs.le,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (by positivity),
    ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hc, ← ENNReal.ofReal_mul hc]

private theorem test_lower (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 1 ≤ R)
    {x : ℝ} (hx : x ∈ Icc (2 * R) (3 * R)) :
    Real.log R / (3 * R) ^ μ * R ≤
      logPotential μ ((Icc 0 R).indicator fun _ => 1) x := by
  have hdist (y : ℝ) (hy : y ∈ Icc 0 R) : R ≤ |y - x| ∧ |y - x| ≤ 3 * R := by
    rw [abs_of_nonpos (by linarith [hx.1, hy.2])]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hpos (y : ℝ) (hy : y ∈ Icc 0 R) : 0 < |y - x| :=
    lt_of_lt_of_le (by linarith) (hdist y hy).1
  unfold logPotential
  have hi : (fun y => (Icc 0 R).indicator (fun _ => (1 : ℝ)) y *
      Real.log |y - x| / |y - x| ^ μ) =
      (Icc 0 R).indicator (fun y => Real.log |y - x| / |y - x| ^ μ) := by
    funext y
    by_cases hy : y ∈ Icc 0 R <;> simp [hy]
  rw [hi, integral_indicator measurableSet_Icc]
  have hc : ContinuousOn (fun y => Real.log |y - x| / |y - x| ^ μ) (Icc 0 R) := by
    have hd : Continuous (fun y : ℝ => |y - x|) := by fun_prop
    exact (hd.continuousOn.log fun y hy => (hpos y hy).ne').div
      (hd.rpow_const (fun _ => Or.inr hμ)).continuousOn
      (fun y hy => (Real.rpow_pos_of_pos (hpos y hy) μ).ne')
  have hI : IntegrableOn (fun y => Real.log |y - x| / |y - x| ^ μ) (Icc (0 : ℝ) R) :=
    hc.integrableOn_compact isCompact_Icc
  have hb (y : ℝ) (hy : y ∈ Icc 0 R) :
      Real.log R / (3 * R) ^ μ ≤ Real.log |y - x| / |y - x| ^ μ := by
    calc
      _ ≤ Real.log |y - x| / (3 * R) ^ μ :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (hdist y hy).1) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left
        (Real.log_nonneg (hR.trans (hdist y hy).1))
        (Real.rpow_pos_of_pos (hpos y hy) _)
        (Real.rpow_le_rpow (abs_nonneg _) (hdist y hy).2 hμ)
  have hconst : IntegrableOn (fun _ : ℝ => Real.log R / (3 * R) ^ μ) (Icc 0 R) :=
    integrableOn_const (by simp [Real.volume_Icc])
  calc
    _ = ∫ _ in Icc (0 : ℝ) R, Real.log R / (3 * R) ^ μ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by linarith)]
      simp [mul_comm]
    _ ≤ _ := setIntegral_mono_on hconst hI measurableSet_Icc hb

theorem OMA.solution : type_of% @OMA.S_mo_272122.main := by
  intro p q hp hpq h
  obtain ⟨C, hC⟩ := h
  let μ := 1 + 1 / q - 1 / p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hμ : 0 ≤ μ := by
    have h₁ : 1 / p < 1 := (div_lt_iff₀ hp0).2 (by simpa using hp)
    have h₂ : 0 < 1 / q := by positivity
    dsimp [μ]
    linarith
  let R := Real.exp ((C : ℝ) * (3 : ℝ) ^ μ + 1)
  have hR : 1 ≤ R := Real.one_le_exp (add_nonneg (mul_nonneg C.coe_nonneg (by positivity)) zero_le_one)
  have hR0 : 0 < R := by linarith
  let f : ℝ → ℝ := (Icc 0 R).indicator fun _ => 1
  let a := Real.log R / (3 * R) ^ μ * R
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (div_nonneg (Real.log_nonneg hR) (by positivity)) hR0.le
  have hf : MemLp f (ENNReal.ofReal p) volume :=
    memLp_indicator_const (μ := volume) (p := ENNReal.ofReal p) measurableSet_Icc 1
      (Or.inr (by simp [Real.volume_Icc]))
  have hlower : eLpNorm ((Icc (2 * R) (3 * R)).indicator fun _ => a)
      (ENNReal.ofReal q) volume ≤ eLpNorm (logPotential μ f) (ENNReal.ofReal q) volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Icc (2 * R) (3 * R)
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg ha]
      exact (test_lower μ R hμ hR hx).trans (le_abs_self _)
    · simp [hx]
  have hle := hlower.trans (hC f hf)
  change _ ≤ (C : ℝ≥0∞) * eLpNorm ((Icc 0 R).indicator fun _ => (1 : ℝ))
    (ENNReal.ofReal p) volume at hle
  rw [interval_eLpNorm _ _ _ _ hq0 ha (by linarith),
    interval_eLpNorm _ _ _ _ hp0 zero_le_one hR0.le,
    show 3 * R - 2 * R = R by ring, sub_zero, one_mul,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at hle
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  have hpow : R ^ (1 / q) * R / R ^ μ = R ^ (1 / p) := by
    nth_rw 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0, ← Real.rpow_sub hR0]
    congr 1
    dsimp [μ]
    ring
  have hfact : a * R ^ (1 / q) = Real.log R / (3 : ℝ) ^ μ * R ^ (1 / p) := by
    change Real.log R / (3 * R) ^ μ * R * R ^ (1 / q) = _
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR0.le]
    calc
      _ = Real.log R / (3 : ℝ) ^ μ * (R ^ (1 / q) * R / R ^ μ) := by ring
      _ = _ := by rw [hpow]
  rw [hfact] at hh
  have hlog := le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hR0 (1 / p))
  have hbad := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) μ)).mp hlog
  have hRlog : Real.log R = (C : ℝ) * (3 : ℝ) ^ μ + 1 := Real.log_exp _
  rw [hRlog] at hbad
  linarith
