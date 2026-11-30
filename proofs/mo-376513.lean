import OMAStatements.S_mo_376513

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  have log_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      (∀ t : ℝ, charFun μ t ≠ 0) ↔
        ∃! ψ : C(ℝ, ℂ), ψ 0 = 0 ∧ Complex.exp ∘ ψ = charFun μ := by
    constructor
    · intro h
      exact Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
        ⟨charFun μ, continuous_charFun⟩ (a₀ := 0) (e₀ := 0)
        (by simp) (fun t => h t)
    · rintro ⟨ψ, ⟨_, hψ⟩, _⟩ t
      rw [← hψ]
      exact Complex.exp_ne_zero _
  refine ⟨log_iff, ?_, ?_⟩
  · intro μ _ ψ hψ
    constructor
    · intro he
      have hn (t : ℝ) : charFun μ t ≠ 0 := by
        rw [← he]
        exact Complex.exp_ne_zero _
      obtain ⟨χ, hχ, hu⟩ := (log_iff μ).mp hn
      exact ⟨χ, ⟨hχ, (hu ψ ⟨hψ, he⟩).symm⟩, fun f hf => hu f hf.1⟩
    · rintro ⟨χ, ⟨⟨_, he⟩, rfl⟩, _⟩
      exact he
  · let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
    refine ⟨μ, ⟨?_⟩, Real.pi, ?_⟩
    · norm_num [μ, Measure.add_apply, MeasurableSet.univ]
      rw [← two_mul, ENNReal.mul_inv_cancel] <;> norm_num
    · rw [charFun_apply_real, show μ = _ from rfl, integral_smul_measure, integral_add_measure]
      · simp [integral_dirac, Complex.exp_pi_mul_I]
      · exact integrable_dirac (by simp)
      · exact integrable_dirac (by simp)
