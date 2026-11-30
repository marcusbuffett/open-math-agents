import OMAStatements.S_mo_460606
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_460606
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_460606.main := by
  classical
  intro d k N hN sites W hW h0 hfin i ν μ estimate
  let E := EuclideanSpace ℝ (Fin d)
  let V := volume.real W
  have hV : 0 < V := ENNReal.toReal_pos h0 hfin
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have : IsProbabilityMeasure ν := ⟨by
    change ((volume W)⁻¹ • volume.restrict W) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel h0 hfin]⟩
  have hc : MeasurableSet (cell sites i) := by
    have he : cell sites i = ⋂ j : Fin k, {x : E | dist x (sites i) ≤ dist x (sites j)} := by
      ext x
      rw [Set.mem_iInter]
      rfl
    rw [he]
    exact (isClosed_iInter fun j : Fin k ↦
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).measurableSet
  let I := (cell sites i).indicator (fun _ : E ↦ (1 : ℝ))
  let S (x : Fin N → E) := ∑ j, I (x j)
  have hb (x : E) : I x ∈ Icc 0 1 := by
    by_cases hx : x ∈ cell sites i <;> simp [I, hx]
  have hm : Measurable I := measurable_const.indicator hc
  have hLp : MemLp I 2 ν := MemLp.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  have hSLp : MemLp S 2 μ :=
    memLp_finsetSum _ fun j _ ↦ hLp.comp_measurePreserving (measurePreserving_eval _ j)
  have hI : (∫ x, I x ∂ν) = volume.real (W ∩ cell sites i) / V := by
    rw [integral_indicator hc, setIntegral_const, smul_eq_mul, mul_one]
    change (((volume W)⁻¹ • volume.restrict W) (cell sites i)).toReal = _
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hc, ENNReal.toReal_mul,
      ENNReal.toReal_inv, inter_comm W, div_eq_mul_inv, mul_comm]
    rfl
  have hS : (∫ x, S x ∂μ) = (N : ℝ) * (∫ x, I x ∂ν) := by
    unfold S
    rw [integral_finsetSum]
    · calc
        _ = ∑ _ : Fin N, (∫ x, I x ∂ν) := Finset.sum_congr rfl fun j _ ↦
          integral_comp_eval (μ := fun _ : Fin N ↦ ν) (i := j) hm.aestronglyMeasurable
        _ = _ := by simp
    · exact fun j _ ↦ integrable_comp_eval (μ := fun _ : Fin N ↦ ν) (i := j)
        (hLp.integrable (by norm_num))
  have hmean : (∫ x, estimate x ∂μ) = volume.real (W ∩ cell sites i) := by
    change (∫ x, V * S x / (N : ℝ) ∂μ) = _
    simp_rw [mul_div_assoc, div_eq_mul_inv]
    rw [integral_const_mul, integral_mul_const, hS, hI]
    field_simp
  refine ⟨hmean, fun ε hε ↦ ?_⟩
  have hv : variance S μ ≤ (N : ℝ) / 4 := by
    have he : S = ∑ j : Fin N, fun x : Fin N → E ↦ I (x j) := by ext x; simp [S, Finset.sum_apply]
    rw [he, variance_sum_pi (fun _ ↦ hLp)]
    have hh : variance I ν ≤ (1 / 4 : ℝ) := by
      convert variance_le_sq_of_bounded (μ := ν) (Filter.Eventually.of_forall hb) hm.aemeasurable using 1
      norm_num
    simpa [div_eq_mul_inv] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun _ _ ↦ hh)
  let c := (N : ℝ) * ε / V
  have hc' : 0 < c := by dsimp [c]; positivity
  have hset : {x | ε ≤ |estimate x - volume.real (W ∩ cell sites i)|} =
      {x | c ≤ |S x - ∫ y, S y ∂μ|} := by
    ext x
    change ε ≤ |V * S x / (N : ℝ) - volume.real (W ∩ cell sites i)| ↔
      c ≤ |S x - ∫ y, S y ∂μ|
    have he : V * S x / (N : ℝ) - volume.real (W ∩ cell sites i) =
        (V / (N : ℝ)) * (S x - ∫ y, S y ∂μ) := by
      rw [hS, hI]
      field_simp
    rw [he, abs_mul, abs_of_pos (div_pos hV hNr), ← div_le_iff₀' (div_pos hV hNr)]
    dsimp [c]
    field_simp
  rw [hset]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hSLp hc')
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S μ) (sq_nonneg c))] at hh
  refine hh.trans ((div_le_div_of_nonneg_right hv (sq_nonneg c)).trans_eq ?_)
  dsimp [c]
  field_simp
  rfl
