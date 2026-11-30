import OMAStatements.S_mo_161039

open MeasureTheory Set Metric OMA.S_mo_161039
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v _ h hh
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let P := homeomorphUnitSphereProd E
  let U := sphere (0 : E) 1
  let R := Ioi (0 : ℝ)
  let F : U × R → ℝ≥0∞ := fun z => gaussianDensity μ v (z.2.val • z.1.val) * h z.1.val
  have hD : Measurable (gaussianDensity μ v) := by unfold gaussianDensity; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hpolar := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hrank : Module.finrank ℝ E - 1 = d := by simp [E]
  simp only [hrank] at hpolar
  rw [lintegral_withDensity_eq_lintegral_mul _ hD (by fun_prop)]
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E),
        gaussianDensity μ v x.val * h (‖x.val‖⁻¹ • x.val) ∂((volume : Measure E).comap Subtype.val) := by
      have he := lintegral_subtype_comap (μ := (volume : Measure E))
        (measurableSet_singleton (0 : E)).compl
        (fun x : E => gaussianDensity μ v x * h (‖x‖⁻¹ • x))
      rw [restrict_compl_singleton] at he
      exact he.symm
    _ = ∫⁻ z, F z ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow d) := by
      rw [← hpolar.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F]
      apply lintegral_congr
      intro x
      have he : (P x).2.val • (P x).1.val = x.val := by
        simpa only [P, homeomorphUnitSphereProd_symm_apply_coe] using
          congrArg Subtype.val (P.symm_apply_apply x)
      change _ = gaussianDensity μ v ((P x).2.val • (P x).1.val) * h (P x).1.val
      rw [he]
      simp [P]
    _ = _ := by
      rw [lintegral_prod F hF.aemeasurable]
      apply lintegral_congr
      intro u
      change (∫⁻ r : R, gaussianDensity μ v (r.val • u.val) * h u.val
          ∂(Measure.volumeIoiPow d)) = _
      rw [lintegral_mul_const _ (by fun_prop), mul_comm _ (h u.val)]
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      convert lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => gaussianDensity μ v (r • u.val) * ENNReal.ofReal (r ^ d)) using 1
      simp only [Pi.mul_apply, mul_comm]
