import OMAStatements.S_mo_336405
import Mathlib

open OMA.S_mo_336405 Filter Topology Asymptotics

private theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  cases n <;> simp only [radius]
  · exact le_rfl
  · positivity

private theorem half_limit : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  constructor
  · have hmass : Summable mass := by
      apply (summable_nat_add_iff 1).mp
      simpa only [mass, height, radius, pow_right_comm] using
        summable_geometric_of_lt_one (show (0 : ℝ) ≤ (1 / 2) ^ 2 by positivity)
          (show (1 / 2 : ℝ) ^ 2 < 1 by norm_num)
    constructor
    · apply (summable_nat_add_iff 1).mp
      have heq : (fun n : ℕ => mass (n + 1) * radius (n + 1) ^ 2) =
          (fun n => ((1 / 2 : ℝ) ^ 4) ^ n) := by
        funext n
        simp only [mass, height, radius, ← pow_add, ← pow_mul]
        congr 1
        omega
      rw [heq]
      exact summable_geometric_of_lt_one (by positivity) (by norm_num)
    · refine ⟨fun _ => 1, fun _ => zero_le_one, by simpa using hmass, ?_⟩
      intro n m
      have hn := radius_nonneg n
      have hm := radius_nonneg m
      have hsq := Real.sq_sqrt (abs_nonneg (height n - height m))
      have hsn := Real.sqrt_nonneg |height n - height m|
      have hle : |radius n - radius m| ≤ Real.sqrt |height n - height m| := by
        have hsqle : |radius n - radius m| ^ 2 ≤ |height n - height m| := by
          rcases le_total (radius n) (radius m) with h | h
          · have ht : height n - height m ≤ 0 := by
              unfold height
              nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn hm)]
            rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos ht]
            unfold height
            nlinarith [mul_nonneg hn (sub_nonneg.mpr h)]
          · have ht : 0 ≤ height n - height m := by
              unfold height
              nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn hm)]
            rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg ht]
            unfold height
            nlinarith [mul_nonneg hm (sub_nonneg.mpr h)]
        nlinarith [abs_nonneg (radius n - radius m)]
      linarith
  · intro γ hγ hg
    obtain ⟨_, g, hgn, hgs, hpair⟩ := hg
    rcases hγ.isBigO_sub.exists_nonneg with ⟨C, hC, hbound⟩
    have ht : Tendsto (fun n : ℕ => height (n + 1)) atTop (𝓝 0) := by
      simpa only [height, radius, zero_pow (by decide : (2 : ℕ) ≠ 0)] using half_limit.pow 2
    have hd : ∀ᶠ n : ℕ in atTop, dist (γ (height (n + 1))) (γ 0) ≤ C * height (n + 1) := by
      filter_upwards [ht.eventually hbound.bound] with n hn
      simpa [dist_eq_norm, abs_of_nonneg (sq_nonneg (radius (n + 1))), height] using hn
    have hw : Summable (fun n : ℕ => (radius (n + 1) * g (n + 1)) ^ 2) := by
      simpa only [mass, height, mul_pow] using (summable_nat_add_iff 1).mpr hgs
    have hl : Tendsto (fun n : ℕ => radius (n + 1) * g (n + 1)) atTop (𝓝 0) := by
      have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hw.tendsto_atTop_zero
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq
        (mul_nonneg (radius_nonneg _) (hgn _))] using hs
    have hlimit : Tendsto (fun n : ℕ => C * (radius (n + 1) * g (n + 1) +
        radius (n + 1) * g 0)) atTop (𝓝 0) := by
      simpa [radius] using (hl.add (half_limit.mul_const (g 0))).const_mul C
    have hlarge : ∀ᶠ n : ℕ in atTop,
        1 ≤ C * (radius (n + 1) * g (n + 1) + radius (n + 1) * g 0) := by
      filter_upwards [hd] with n hn
      have hp := hpair (n + 1) 0
      have hr : 0 < radius (n + 1) := by simp only [radius]; positivity
      simp only [radius, height, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hp
      rw [abs_of_nonneg (by positivity)] at hp
      have h :=
        hp.trans (mul_le_mul_of_nonneg_right hn (add_nonneg (hgn _) (hgn _)))
      apply le_of_mul_le_mul_left ?_ hr
      change radius (n + 1) ≤ C * radius (n + 1) ^ 2 * (g (n + 1) + g 0) at h
      calc
        radius (n + 1) * 1 ≤ C * radius (n + 1) ^ 2 * (g (n + 1) + g 0) := by
          rw [mul_one]
          exact h
        _ = radius (n + 1) *
            (C * (radius (n + 1) * g (n + 1) + radius (n + 1) * g 0)) := by ring
    have hsmall := hlimit.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact (hlarge.and hsmall).exists.elim (fun _ ⟨hle, hlt⟩ => (not_lt_of_ge hle) hlt)
