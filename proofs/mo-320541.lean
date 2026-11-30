import OMAStatements.S_mo_320541
import Mathlib

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
open OMA.S_mo_320541

private def scale (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => c * f x

private theorem scale_periodic {c : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hf : PositivePeriodic f) : PositivePeriodic (scale c f) := by
  refine ⟨contDiff_const.mul hf.1, ?_, fun x => mul_pos hc (hf.2.2 x)⟩
  intro x
  rw [scale, scale, hf.2.1 x]

private theorem mass_pos {f : ℝ → ℝ} (hf : PositivePeriodic f) : 0 < mass f :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((hf.1.continuous.pow 2).intervalIntegrable 0 1) (fun x => pow_pos (hf.2.2 x) _) (by norm_num)

private theorem mass_scale (c : ℝ) (f : ℝ → ℝ) : mass (scale c f) = c ^ 2 * mass f := by
  simp only [mass, scale, mul_pow, intervalIntegral.integral_const_mul]

private theorem energy_scale {c : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hf : PositivePeriodic f) :
    energy (scale c f) = c ^ 2 * energy f - c ^ 2 * mass f * Real.log c := by
  have hpow : Continuous fun x => f x ^ 2 := hf.1.continuous.pow 2
  have hlog : Continuous fun x => Real.log (f x) :=
    hf.1.continuous.log fun x => (hf.2.2 x).ne'
  have hEq (x : ℝ) : (scale c f x) ^ 2 * Real.log (scale c f x) =
      c ^ 2 * (f x ^ 2 * Real.log (f x)) + (c ^ 2 * Real.log c) * f x ^ 2 := by
    simp only [scale, Real.log_mul hc.ne' (hf.2.2 x).ne']
    ring
  have hd : deriv (scale c f) = fun x => c * deriv f x := deriv_const_mul_field' c
  simp only [energy, mass, hd, mul_pow, intervalIntegral.integral_const_mul]
  simp_rw [hEq]
  have h1 : Continuous fun x => c ^ 2 * (f x ^ 2 * Real.log (f x)) :=
    continuous_const.mul (hpow.mul hlog)
  have h2 : Continuous fun x => (c ^ 2 * Real.log c) * f x ^ 2 :=
    continuous_const.mul hpow
  rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem log_sqrt_weight {p : ℝ} (hp : 0 < p) :
    Real.log (Real.sqrt p) = Real.log p / 2 := by
  have h := Real.log_pow (Real.sqrt p) 2
  rw [Real.sq_sqrt hp.le] at h
  norm_num at h
  linarith

private theorem weighted_energy {f : ℝ → ℝ} (hf : PositivePeriodic f)
    (hm : mass f = 1) {p : ℝ} (hp : 0 < p) :
    energy (scale (Real.sqrt p) f) = p * energy f - p * Real.log p / 2 := by
  rw [energy_scale (Real.sqrt_pos.2 hp) hf, Real.sq_sqrt hp.le, hm,
    log_sqrt_weight hp]
  ring

private theorem normalized {f : ℝ → ℝ} (hf : PositivePeriodic f) :
    ∃ g, PositivePeriodic g ∧ mass g = 1 ∧ f = scale (Real.sqrt (mass f)) g := by
  have hm := mass_pos hf
  have hs := Real.sqrt_pos.2 hm
  refine ⟨scale (Real.sqrt (mass f))⁻¹ f, scale_periodic (inv_pos.2 hs) hf, ?_, ?_⟩
  · rw [mass_scale, inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  · funext x
    simp only [scale, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hfg
  let p := mass f
  let q := mass g
  have hp : 0 < p := mass_pos hf
  have hq : 0 < q := mass_pos hg
  have hpq : p + q = 1 := hfg
  obtain ⟨f₀, hf₀, hmf, hsf⟩ := normalized hf
  obtain ⟨g₀, hg₀, hmg, hsg⟩ := normalized hg
  let E := energy f + energy g
  have hE : E = p * energy f₀ + q * energy g₀ -
      (p * Real.log p + q * Real.log q) / 2 := by
    change energy f + energy g = _
    nth_rw 1 [hsf, hsg]
    rw [weighted_energy hf₀ hmf hp, weighted_energy hg₀ hmg hq]
    ring
  have hpen : p * Real.log p + q * Real.log q < 0 :=
    add_neg (mul_neg_of_pos_of_neg hp (Real.log_neg hp (by linarith)))
      (mul_neg_of_pos_of_neg hq (Real.log_neg hq (by linarith)))
  obtain ⟨w, hw, hmw, hlt⟩ : ∃ w, PositivePeriodic w ∧ mass w = 1 ∧ energy w < E := by
    by_cases hle : energy f₀ ≤ energy g₀
    · refine ⟨f₀, hf₀, hmf, ?_⟩
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hle), congrArg (energy f₀ * ·) hpq]
    · refine ⟨g₀, hg₀, hmg, ?_⟩
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_ge hle)), congrArg (energy g₀ * ·) hpq]
  let penalized := fun t : ℝ => energy w -
    ((1 - t) * Real.log (1 - t) + t * Real.log t) / 2
  have hlim : Tendsto penalized (𝓝[>] 0) (𝓝 (energy w)) := by
    have hcont : Continuous penalized := continuous_const.sub
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id) |>.add
        Real.continuous_mul_log).div_const 2)
    have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [penalized] using ht
  have hlt' := hlim.eventually_lt tendsto_const_nhds hlt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  obtain ⟨t, hlt', ht, ht'⟩ := (hlt'.and (hpos.and hsmall)).exists
  have h1t : 0 < 1 - t := sub_pos.mpr ht'
  refine ⟨scale (Real.sqrt (1 - t)) w, scale (Real.sqrt t) w,
    scale_periodic (Real.sqrt_pos.2 h1t) hw, scale_periodic (Real.sqrt_pos.2 ht) hw, ?_, ?_⟩
  · rw [mass_scale, mass_scale, Real.sq_sqrt h1t.le, Real.sq_sqrt ht.le, hmw]
    ring
  · rw [weighted_energy hw hmw h1t, weighted_energy hw hmw ht]
    dsimp [penalized, E] at hlt'
    nlinarith
