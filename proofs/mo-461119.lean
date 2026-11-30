import OMAStatements.S_mo_461119

open OMA.S_mo_461119
open scoped BigOperators

open Complex
open scoped ComplexConjugate
open Set

private theorem diameter (s t : ℝ) (hs : -1 < s) (hst : s ≤ t) (ht : t < 1) :
    separation (s : ℂ) t = (t - s) / (1 - s * t) := by
  have hsa : |s| < 1 := abs_lt.mpr ⟨hs, hst.trans_lt ht⟩
  have hta : |t| < 1 := abs_lt.mpr ⟨hs.trans_le hst, ht⟩
  have hp : 0 < 1 - s * t := by
    have hmul : |s| * |t| < 1 := by
      calc
        |s| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hsa.le (abs_nonneg _)
        _ < 1 := by simpa using hta
    rw [← abs_mul] at hmul
    exact sub_pos.mpr ((le_abs_self _).trans_lt hmul)
  simp only [separation, conj_ofReal, norm_div, ← ofReal_sub, ← ofReal_mul, ← ofReal_one,
    norm_real, Real.norm_eq_abs, abs_of_pos hp, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub,
    mul_comm t s]

private theorem diameter_imaginary (s t : ℝ) :
    separation (s * I) (t * I) = separation (s : ℂ) t := by
  unfold separation
  rw [← sub_mul, norm_div, norm_mul, norm_I, mul_one, norm_div]
  congr 2
  simp only [map_mul, conj_ofReal, conj_I]
  linear_combination ((s : ℂ) * t) * I_sq

private theorem artanh_crossRatio (s t : ℝ) (hs : -1 < s) (hst : s ≤ t) (ht : t < 1) :
    Real.artanh ((t - s) / (1 - s * t)) = Real.artanh t - Real.artanh s := by
  have hsa : |s| < 1 := abs_lt.mpr ⟨hs, hst.trans_lt ht⟩
  have hta : |t| < 1 := abs_lt.mpr ⟨hs.trans_le hst, ht⟩
  have hp : 0 < 1 - s * t := by
    have hmul : |s| * |t| < 1 := by
      calc
        |s| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hsa.le (abs_nonneg _)
        _ < 1 := by simpa using hta
    rw [← abs_mul] at hmul
    exact sub_pos.mpr ((le_abs_self _).trans_lt hmul)
  have hm : 1 - s ≠ 0 := by linarith
  have hn : 1 - t ≠ 0 := by linarith
  have ho : 1 + s ≠ 0 := by linarith
  have hplus : 1 + (t - s) / (1 - s * t) = (1 + t) * (1 - s) / (1 - s * t) := by
    apply (eq_div_iff hp.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have hminus : 1 - (t - s) / (1 - s * t) = (1 - t) * (1 + s) / (1 - s * t) := by
    apply (eq_div_iff hp.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have hx : (1 + (t - s) / (1 - s * t)) / (1 - (t - s) / (1 - s * t)) =
      ((1 + t) / (1 - t)) / ((1 + s) / (1 - s)) := by
    rw [hplus, hminus, div_div_div_cancel_right₀ hp.ne']
    field_simp [hm, hn, ho]
  have hd1 : (t - s) / (1 - s * t) ≤ 1 := by
    have hh : 0 < (1 - t) * (1 + s) / (1 - s * t) :=
      div_pos (mul_pos (by linarith) (by linarith)) hp
    rw [← hminus] at hh
    linarith
  have hd0 : 0 ≤ (t - s) / (1 - s * t) := div_nonneg (sub_nonneg.mpr hst) hp.le
  rw [Real.artanh_eq_half_log ⟨by linarith, hd1⟩,
    Real.artanh_eq_half_log ⟨(abs_lt.mp hta).1.le, ht.le⟩,
    Real.artanh_eq_half_log ⟨hs.le, (abs_lt.mp hsa).2.le⟩,
    hx, Real.log_div (div_ne_zero (by linarith) hn) (div_ne_zero ho hm)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_461119.main := by
  constructor
  · intro z
    simp [reflect]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simpa [reflect, disk, Metric.mem_ball, dist_zero_right] using hz
  · intro z w
    have h (a b : ℂ) : separation (conj a) (conj b) = separation a b := by
      unfold separation
      rw [← Complex.norm_conj ((a - b) / (1 - conj b * a))]
      simp
    exact congrArg (max (separation z.1 w.1)) (h z.2 w.2)
  · exact ⟨analyticOnNhd_id, analyticOnNhd_id, fun z _ w _ => max_self _⟩
  · intro s t hs hst ht
    simp only [bidiskSeparation, max_self, diameter_imaginary, diameter s t hs hst ht,
      artanh_crossRatio s t hs hst ht, and_self]
  · rintro ⟨f, ⟨hf, hg, hiso⟩, hreal, him⟩
    obtain ⟨z₀, hz₀, hz₀f⟩ := hreal 0 (by norm_num)
    have hz₀f' : f z₀ = (0, 0) := by simpa [reflect] using hz₀f
    have hcl : z₀ ∈ closure ({z | (f z).1 = (f z).2} \ {z₀}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (ε / 4) (1 / 2)
      have htp : 0 < t := lt_min (by linarith) (by norm_num)
      have ht1 : |t| < 1 := by rw [abs_of_pos htp]; exact (min_le_right ..).trans_lt (by norm_num)
      obtain ⟨z, hz, hzf⟩ := hreal t ht1
      have hzf' : f z = ((t : ℂ), (t : ℂ)) := by simpa [reflect] using hzf
      have hsep := hiso z hz z₀ hz₀
      rw [hzf', hz₀f'] at hsep
      have he : separation z z₀ = t := by
        rw [← hsep]
        simp [bidiskSeparation, separation, abs_of_pos htp]
      have hn (w : ℂ) (hw : w ∈ disk) : ‖w‖ < 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using hw
      have hprod : ‖conj z₀ * z‖ < 1 := by
        rw [norm_mul, norm_conj]
        exact (mul_le_mul_of_nonneg_right (hn z₀ hz₀).le (norm_nonneg _)).trans_lt (by simpa using hn z hz)
      have hden : ‖(1 : ℂ) - conj z₀ * z‖ ≤ 2 := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖conj z₀ * z‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
      have hdenp : 0 < ‖(1 : ℂ) - conj z₀ * z‖ := by
        apply norm_pos_iff.mpr
        intro heq
        rw [← sub_eq_zero.mp heq, norm_one] at hprod
        exact (lt_irrefl _) hprod
      have hdist : ‖z - z₀‖ = t * ‖1 - conj z₀ * z‖ := by
        rw [separation, norm_div] at he
        exact (div_eq_iff hdenp.ne').mp he
      refine ⟨z, ⟨by simp [hzf'], ?_⟩, ?_⟩
      · intro hzz
        have heq : z = z₀ := hzz
        rw [heq, hz₀f'] at hzf'
        have := congrArg (fun w : ℂ × ℂ => w.1.re) hzf'
        simp at this
        linarith
      · rw [dist_comm, dist_eq_norm, hdist]
        exact (mul_le_mul_of_nonneg_left hden htp.le).trans_lt (by
          have htε : t ≤ ε / 4 := min_le_left ..; linarith)
    have hh := hf.eqOn_of_preconnected_of_frequently_eq hg
      ((convex_ball (0 : ℂ) 1).isPreconnected) hz₀
      (mem_closure_ne_iff_frequently_within.mp hcl)
    obtain ⟨z, hz, hzf⟩ := him (1 / 2) (by norm_num)
    have he := hh hz
    change (f z).1 = (f z).2 at he
    rw [hzf] at he
    apply (show (1 : ℝ) / 2 ≠ -(1 / 2) by norm_num)
    simpa [reflect, Complex.mul_im] using congrArg Complex.im he
