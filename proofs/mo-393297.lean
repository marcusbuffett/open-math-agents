import OMAStatements.S_mo_393297
import Mathlib

open OMA.S_mo_393297

open MeasureTheory Set Filter
open scoped ENNReal
open Real.smoothTransition

theorem OMA.solution : type_of% @OMA.S_mo_393297.main := by
  let f := Real.smoothTransition
  let y (t x : ℝ) := 2 * f (t - x)
  let v (t _ : ℝ) := f t
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Real.smoothTransition.contDiff
  have hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => y p.1 p.2) := by
    exact contDiff_const.mul (hf.comp (contDiff_fst.sub contDiff_snd))
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => v p.1 p.2) := hf.comp contDiff_fst
  refine ⟨y, v, hy, hv, ?_, ?_, ?_, ?_⟩
  · intro t _ x _
    have hd : HasDerivAt f (deriv f (t-x)) (t-x) :=
      ((hf.differentiable (by simp)) (t-x)).hasDerivAt
    have ht := (hd.comp t ((hasDerivAt_id t).sub_const x)).const_mul 2
    have hx := (hd.comp x ((hasDerivAt_const x t).sub (hasDerivAt_id x))).const_mul 2
    have et : deriv (fun s => y s x) t = 2 * (deriv f (t-x) * 1) := ht.deriv
    have ex : deriv (y t) x = 2 * (deriv f (t-x) * (0-1)) := hx.deriv
    rw [et, ex]
    ring
  · intro t _
    simp [y, v]
  · intro x hx
    change 2 * Real.smoothTransition (0-x) = 0
    rw [zero_of_nonpos (by linarith [hx.1]), mul_zero]
  · have hn (g : ℝ → ℝ) (hg : Continuous g) (C a b : ℝ)
        (hc : 0 ≤ C) (hab : a ≤ b) (hgC : ∀ t, 0 ≤ g t ∧ g t ≤ C) :
        (∫ t in a..b, (g t)^2) ≤ (b-a)*C^2 := by
      have hbnd (t : ℝ) (_ : t ∈ Icc a b) : (g t)^2 ≤ C^2 := by
        have hs := mul_nonneg (sub_nonneg.mpr (hgC t).2) (add_nonneg hc (hgC t).1)
        nlinarith
      have h := intervalIntegral.integral_mono_on hab
        ((hg.pow 2).intervalIntegrable (μ := volume) a b)
        (continuous_const.intervalIntegrable (μ := volume) a b : IntervalIntegrable (fun _ => C^2) volume a b)
        hbnd
      simpa using h
    have cy (t : ℝ) : Continuous (y t) :=
      continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))
    have cY (x : ℝ) : Continuous (fun t => y t x) :=
      continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
    have hyB (t x : ℝ) : 0 ≤ y t x ∧ y t x ≤ 2 := by
      change 0 ≤ 2 * f (t-x) ∧ 2*f (t-x) ≤ 2
      exact ⟨by linarith [nonneg (t-x)], by linarith [le_one (t-x)]⟩
    have hvB (t x : ℝ) : 0 ≤ v t x ∧ v t x ≤ 1 := ⟨nonneg t, le_one t⟩
    have hvSpace (t : ℝ) : spaceL2 v t ≤ 1 := by
      have hh := hn (v t) continuous_const 1 0 1 (by norm_num) (by norm_num) (hvB t)
      unfold spaceL2
      norm_num at hh
      simpa using Real.sqrt_le_sqrt hh
    have sqrtFour : Real.sqrt 4 = 2 := by
      calc
        Real.sqrt 4 = Real.sqrt (2^2) := by norm_num
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hySpace (t : ℝ) : spaceL2 y t ≤ 2 := by
      have hh := hn (y t) (cy t) 2 0 1 (by norm_num) (by norm_num) (hyB t)
      unfold spaceL2
      norm_num at hh
      have hr := Real.sqrt_le_sqrt hh
      rw [sqrtFour] at hr
      exact hr
    have hPlateau (t : ℝ) (ht : 2 ≤ t) (x : ℝ) (hx : x ≤ 1) : y t x = 2 := by
      change 2 * Real.smoothTransition (t-x) = 2
      rw [one_of_one_le (by linarith), mul_one]
    have hySpaceEq (t : ℝ) (ht : 2 ≤ t) : spaceL2 y t = 2 := by
      unfold spaceL2
      have hi : (∫ x in (0:ℝ)..1, (y t x)^2) = ∫ x in (0:ℝ)..1, (2:ℝ)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le zero_le_one] at hx
        change (y t x)^2 = (2:ℝ)^2
        rw [hPlateau t ht x hx.2]
      rw [hi, intervalIntegral.integral_const]
      norm_num [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    let μ := volume.restrict (Ioo (0:ℝ) 4)
    have huY : eLpNormEssSup (spaceL2 y) μ ≤ ENNReal.ofReal 2 :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (show 0 ≤ spaceL2 y t from Real.sqrt_nonneg _)]
        exact hySpace t)
    have huV : eLpNormEssSup (spaceL2 v) μ ≤ ENNReal.ofReal 1 :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (show 0 ≤ spaceL2 v t from Real.sqrt_nonneg _)]
        exact hvSpace t)
    have hYlo : ENNReal.ofReal 2 ≤ eLpNormEssSup (spaceL2 y) μ := by
      have hne : volume.restrict (Ioo (2:ℝ) 4) ≠ 0 := by
        intro h
        have he := congrArg (fun m : Measure ℝ => m Set.univ) h
        norm_num [Measure.restrict_apply, Real.volume_Ioo] at he
      letI : NeBot (ae (volume.restrict (Ioo (2:ℝ) 4))) := ae_neBot.mpr hne
      have hh : ∀ᵐ t ∂volume.restrict (Ioo (2:ℝ) 4), ‖spaceL2 y t‖ₑ ≤
          eLpNormEssSup (spaceL2 y) μ := by
        have hs : Ioo (2 : ℝ) 4 ⊆ Ioo 0 4 := by
          intro t ht
          exact ⟨by linarith [ht.1], ht.2⟩
        apply ae_mono (Measure.restrict_mono hs le_rfl)
        exact ae_le_eLpNormEssSup
      obtain ⟨t, ht, ht'⟩ := (hh.and (ae_restrict_mem measurableSet_Ioo)).exists
      simpa [hySpaceEq t ht'.1.le, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using ht
    have hLY : timeLInfSpaceL2 y = 2 := by
      change (eLpNormEssSup (spaceL2 y) μ).toReal = 2
      rw [le_antisymm huY hYlo, ENNReal.toReal_ofReal (by norm_num)]
    have hLV : timeLInfSpaceL2 v ≤ 1 := by
      change (eLpNormEssSup (spaceL2 v) μ).toReal ≤ 1
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top huV
    have hBV : boundaryL2 v ≤ 2 := by
      have h := hn (fun t => v t 1) Real.smoothTransition.continuous 1 0 4
        (by norm_num) (by norm_num) (fun t => hvB t 1)
      unfold boundaryL2
      norm_num at h
      have hh := Real.sqrt_le_sqrt h
      rw [sqrtFour] at hh
      exact hh
    have hBY : 2 ≤ boundaryL2 y := by
      have hconst : (∫ x in (2:ℝ)..4, (y x 1)^2) = 8 := by
        calc
          _ = ∫ x in (2:ℝ)..4, (2:ℝ)^2 := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 4)] at ht
            change (y t 1)^2 = (2:ℝ)^2
            rw [hPlateau t ht.1 1 le_rfl]
          _ = _ := by rw [intervalIntegral.integral_const]; norm_num
      have hi := (cY 1).pow 2
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable (μ := volume) 0 2) (hi.intervalIntegrable (μ := volume) 2 4)
      have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume)
        (by norm_num : (0:ℝ) ≤ 2) (fun t => sq_nonneg (y t 1))
      change (∫ t in (0:ℝ)..2, (y t 1)^2) + (∫ t in (2:ℝ)..4, (y t 1)^2) =
        ∫ t in (0:ℝ)..4, (y t 1)^2 at hadd
      have h4 : (4 : ℝ) ≤ ∫ t in (0:ℝ)..4, (y t 1)^2 := by linarith
      have hh := Real.sqrt_le_sqrt h4
      rw [sqrtFour] at hh
      exact hh
    intro M hM
    rw [hLY]
    nlinarith [mul_le_mul_of_nonneg_left hBV hM.le, mul_le_mul_of_nonneg_left hBY hM.le]
