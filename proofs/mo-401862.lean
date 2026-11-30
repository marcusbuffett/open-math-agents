import OMAStatements.S_mo_401862
import Mathlib

open OMA.S_mo_401862

open Matrix MeasureTheory ProbabilityTheory

private theorem determinant_formula {n : ℕ} (A C : Fin n → Fin n → ℂ)
    (θ : Fin n → ℝ) :
    gramDeterminant A C θ = determinantMagnitude A * determinantMagnitude C := by
  simp only [gramDeterminant, determinantMagnitude]
  rw [det_mul, det_conjTranspose]
  change (_ * (starRingEnd ℂ) _).re = _
  rw [Complex.mul_conj]
  simp only [Complex.ofReal_re, det_mul, map_mul]
  have hphase : Complex.normSq (phaseMatrix θ).det = 1 := by
    rw [phaseMatrix, det_diagonal, map_prod]
    simp [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
  rw [hphase, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_401862.main := by
  intro n Ω _ μ _ A C θ hA hC
  dsimp only
  have hd : Measurable (fun f : Fin n → Fin n → ℂ => determinantMagnitude f) := by
    unfold determinantMagnitude
    apply Complex.continuous_normSq.measurable.comp
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ =>
        (measurable_pi_apply i).comp (measurable_pi_apply (σ i)))
  have hmul : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
  have hmap :
      Measure.map (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) μ =
        Measure.map (fun z : ℝ × ℝ => z.1 * z.2)
          (Measure.map (fun ω => (determinantMagnitude (A ω), determinantMagnitude (C ω))) μ) := by
    have hpair : Measurable (fun ω => (determinantMagnitude (A ω), determinantMagnitude (C ω))) :=
      (hd.comp hA).prodMk (hd.comp hC)
    rw [Measure.map_map hmul hpair]
    congr 1
    funext ω
    exact determinant_formula (A ω) (C ω) (θ ω)
  refine ⟨hmap, fun hind => ?_⟩
  have hind' : IndepFun (fun ω => determinantMagnitude (A ω))
      (fun ω => determinantMagnitude (C ω)) μ := hind.comp hd hd
  rw [hmap]
  exact congrArg (Measure.map fun z : ℝ × ℝ => z.1 * z.2)
    (hind'.map_prod_eq_prod_map_map (hd.comp hA).aemeasurable (hd.comp hC).aemeasurable)
