import OMAStatements.S_mo_244891
import Mathlib

open MeasureTheory ProbabilityTheory Matrix Set OMA.S_mo_244891
open scoped ENNReal ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hm R t hR ht
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := weight P Q
  let H (x : E) := min R (g x)
  let B (x : E) := max (g x - R) 0
  let SH (x : Fin n → E) := ∑ i, H (x i)
  let SB (x : Fin n → E) := ∑ i, B (x i)
  have hID (x : E) : g x = H x + B x := by
    dsimp [H, B]
    rcases le_total (g x) R with h | h
    · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), add_zero]
    · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h)]
      ring
  have hg0 (x : E) : 0 ≤ g x := Real.exp_nonneg _
  have hgmeas : Measurable g := by
    have hcoord (i : Fin d) : Measurable (fun x : E ↦ WithLp.ofLp x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
    change Measurable (fun x : E ↦ Real.exp (-(WithLp.ofLp x ⬝ᵥ
      ((P⁻¹ - Q⁻¹) *ᵥ WithLp.ofLp x)) / 2))
    unfold dotProduct Matrix.mulVec
    apply Measurable.exp
    apply Measurable.div_const
    apply Measurable.neg
    exact Finset.measurable_sum _ fun i _ ↦ (hcoord i).mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hcoord j))
  have hm0 : 0 < m := div_pos (Real.sqrt_pos.2 hP.det_pos) (Real.sqrt_pos.2 hQ.det_pos)
  have hg : Integrable g ν := by
    by_contra h
    have he := integral_undef h
    change (∫ x, g x ∂ν) = m at hm
    exact hm0.ne' (hm.symm.trans he)
  have hH0 (x : E) : H x ∈ Icc 0 R :=
    ⟨le_min hR.le (hg0 x), min_le_left _ _⟩
  have hHm : Measurable H := measurable_const.min hgmeas
  have hHlp : MemLp H 2 ν :=
    MemLp.of_bound hHm.aestronglyMeasurable R (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hH0 x).1]
      exact (hH0 x).2)
  have hHi : Integrable H ν := hHlp.integrable (by norm_num)
  have hBi : Integrable B ν := by
    have he : (fun x ↦ g x - H x) = B := funext fun x ↦ by linarith [hID x]
    exact he ▸ hg.sub hHi
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hSHlp : MemLp SH 2 μ := by
    refine memLp_finsetSum _ fun i _ ↦ ?_
    exact hHlp.comp_measurePreserving (measurePreserving_eval _ i)
  have hSBi : Integrable SB μ := by
    exact integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hBi
  have hSB0 (x : Fin n → E) : 0 ≤ SB x := by
    exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hSHint : (∫ x, SH x ∂μ) = (n : ℝ) * (∫ x, H x ∂ν) := by
    unfold SH
    rw [integral_finsetSum]
    · calc
        _ = ∑ _ : Fin n, (∫ x, H x ∂ν) := Finset.sum_congr rfl fun i _ ↦
          integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hHi.aestronglyMeasurable
        _ = _ := by simp
    · exact fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hHi
  have hSBint : (∫ x, SB x ∂μ) = (n : ℝ) * (∫ x, B x ∂ν) := by
    unfold SB
    rw [integral_finsetSum]
    · calc
        _ = ∑ _ : Fin n, (∫ x, B x ∂ν) := Finset.sum_congr rfl fun i _ ↦
          integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hBi.aestronglyMeasurable
        _ = _ := by simp
    · exact fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hBi
  have hmean : (∫ x, SH x ∂μ) + (∫ x, SB x ∂μ) = (n : ℝ) * m := by
    rw [hSHint, hSBint, ← mul_add, ← integral_add hHi hBi]
    simp_rw [← hID]
    exact congrArg ((n : ℝ) * ·) hm
  have hvar : variance SH μ ≤ (n : ℝ) * (R / 2) ^ 2 := by
    have he : SH = ∑ i : Fin n, fun x : Fin n → E ↦ H (x i) := by
      funext x
      simp [SH, Finset.sum_apply]
    rw [he, variance_sum_pi (fun _ ↦ hHlp)]
    have hh : variance H ν ≤ (R / 2) ^ 2 := by
      simpa using variance_le_sq_of_bounded (Filter.Eventually.of_forall hH0) hHm.aemeasurable
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ hh)
  let c := (n : ℝ) * t / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let A : Set (Fin n → E) := {x | c ≤ |SH x - ∫ y, SH y ∂μ|}
  let C : Set (Fin n → E) := {x | c ≤ |SB x - ∫ y, SB y ∂μ|}
  have hsub : {x : Fin n → E | t ≤ |(∑ i, g (x i)) / (n : ℝ) - m|} ⊆ A ∪ C := by
    intro x hx
    by_contra! hn'
    have hA : |SH x - ∫ y, SH y ∂μ| < c := lt_of_not_ge (fun h ↦ hn' (Or.inl h))
    have hC : |SB x - ∫ y, SB y ∂μ| < c := lt_of_not_ge (fun h ↦ hn' (Or.inr h))
    have he : ∑ i, g (x i) = SH x + SB x := by simp [SH, SB, hID, Finset.sum_add_distrib]
    have hh : |(∑ i, g (x i)) - (n : ℝ) * m| < (n : ℝ) * t := by
      rw [he, ← hmean, show SH x + SB x - ((∫ y, SH y ∂μ) + ∫ y, SB y ∂μ) =
          (SH x - ∫ y, SH y ∂μ) + (SB x - ∫ y, SB y ∂μ) by ring]
      exact (abs_add_le _ _).trans_lt (by dsimp [c] at hA hC; linarith)
    have he' : ((∑ i, g (x i)) - (n : ℝ) * m) / (n : ℝ) =
        (∑ i, g (x i)) / (n : ℝ) - m := by field_simp
    change t ≤ |(∑ i, g (x i)) / (n : ℝ) - m| at hx
    rw [← he', abs_div, abs_of_pos hN] at hx
    exact (not_lt_of_ge ((le_div_iff₀ hN).mp hx)) (by simpa [mul_comm] using hh)
  have hA : μ.real A ≤ R ^ 2 / ((n : ℝ) * t ^ 2) := by
    have hh : μ A ≤ ENNReal.ofReal (variance SH μ / c ^ 2) :=
      meas_ge_le_variance_div_sq hSHlp hc
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg SH μ) (sq_nonneg _))] at hh'
    refine hh'.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg c)).trans_eq ?_)
    dsimp [c]
    field_simp
  have hC : μ.real C ≤ 4 * (∫ x, B x ∂ν) / t := by
    let e := ∫ x, SB x ∂μ
    have he : 0 ≤ e := integral_nonneg hSB0
    have hint : Integrable (fun x ↦ |SB x - e|) μ := (hSBi.sub (integrable_const e)).abs
    have hmkv := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ abs_nonneg (SB x - e)) hint c
    have hbnd : (∫ x, |SB x - e| ∂μ) ≤ 2 * e := by
      calc
        _ ≤ ∫ x, SB x + e ∂μ := integral_mono hint (hSBi.add (integrable_const _)) fun x ↦ by
          rw [abs_le]
          exact ⟨by linarith [hSB0 x], by linarith⟩
        _ = _ := by rw [integral_add hSBi (integrable_const _)]; simp [e]; ring
    have hc' : μ.real C ≤ (2 * e) / c := (le_div_iff₀ hc).2 (by
      simpa only [mul_comm] using hmkv.trans hbnd)
    refine hc'.trans_eq ?_
    dsimp [e, c]
    rw [hSBint]
    field_simp
    ring
  have hμA : μ A ≠ ∞ := (measure_lt_top μ _).ne
  have hμC : μ C ≠ ∞ := (measure_lt_top μ _).ne
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμA, hμC⟩)
    ((measure_mono hsub).trans (measure_union_le A C))
  rw [ENNReal.toReal_add hμA hμC] at hh
  exact hh.trans (add_le_add hA hC)
