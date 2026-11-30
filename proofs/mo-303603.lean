import OMAStatements.S_mo_303603

open MeasureTheory OMA.S_mo_303603
open scoped BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _ μ ν σ _ _ _
  let gap (κ η : Measure X) (f : X →ᵇ ℝ) :=
    (∫ x, f x ∂κ) - ∫ x, f x ∂η
  let A (κ η : Measure X) := {r | ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ r = gap κ η f}
  have normGap {κ η : Measure X} [IsProbabilityMeasure κ] [IsProbabilityMeasure η]
      (f : X →ᵇ ℝ) (hf : ‖f‖ ≤ 1) : gap κ η f ≤ 2 := by
    have hκ := f.norm_integral_le_norm κ
    have hη := f.norm_integral_le_norm η
    rw [Real.norm_eq_abs, abs_le] at hκ hη
    change (∫ x, f x ∂κ) - (∫ x, f x ∂η) ≤ 2
    linarith [hκ.2, hη.1]
  have bdd {κ η : Measure X} [IsProbabilityMeasure κ] [IsProbabilityMeasure η] :
      BddAbove (A κ η) := ⟨2, fun _ ⟨f, hf, hr⟩ => hr ▸ normGap f hf⟩
  have memZero (κ η : Measure X) : 0 ∈ A κ η := ⟨0, by simp, by simp [gap]⟩
  have form {κ η : Measure X} [IsProbabilityMeasure κ] [IsProbabilityMeasure η] :
      productDistance κ η = sSup (A κ η) := by
    unfold productDistance
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    apply exists_congr fun f => and_congr_right fun _ => ?_
    rw [integral_sub ((f.integrable κ).comp_fst η) ((f.integrable η).comp_snd κ),
      integral_fun_fst, integral_fun_snd]
    simp [gap]
  have symm {κ η : Measure X} [IsProbabilityMeasure κ] [IsProbabilityMeasure η] :
      productDistance κ η = productDistance η κ := by
    have sub (u v : Measure X) : A u v ⊆ A v u := by
      rintro r ⟨f, hf, hr⟩
      refine ⟨-f, by simpa using hf, ?_⟩
      rw [hr]
      simp only [gap, BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg]
      ring
    rw [form, form]
    congr 1
    exact (sub κ η).antisymm (sub η κ)
  have bound {κ η : Measure X} [IsProbabilityMeasure κ] [IsProbabilityMeasure η]
      (f : X →ᵇ ℝ) (hf : ‖f‖ ≤ 1) : gap κ η f ≤ productDistance κ η := by
    rw [form]
    exact le_csSup bdd ⟨f, hf, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, symm, ?_⟩
  · rw [form]
    exact le_csSup bdd (memZero _ _)
  · rw [form]
    exact csSup_le ⟨0, memZero _ _⟩ fun _ ⟨f, hf, hr⟩ => hr ▸ normGap f hf
  · constructor
    · intro h
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro f
      let a := (‖f‖ + 1)⁻¹
      have ha : 0 < a := by dsimp [a]; positivity
      let g : X →ᵇ ℝ := a • f
      have hg : ‖g‖ ≤ 1 := by
        rw [show ‖g‖ = ‖a‖ * ‖f‖ from norm_smul _ _, Real.norm_eq_abs, abs_of_pos ha]
        dsimp [a]
        rw [inv_mul_eq_div]
        exact (div_le_one (by positivity)).2 (by linarith)
      have h₁ := bound (κ := μ) (η := ν) g hg
      have h₂ := bound (κ := ν) (η := μ) g hg
      rw [symm (κ := ν) (η := μ), h] at h₂
      rw [h] at h₁
      have hval : (∫ x, g x ∂μ) = ∫ x, g x ∂ν := by dsimp [gap] at h₁ h₂; linarith
      change (∫ x, a * f x ∂μ) = ∫ x, a * f x ∂ν at hval
      rw [integral_const_mul, integral_const_mul] at hval
      exact mul_left_cancel₀ ha.ne' hval
    · rintro rfl
      rw [form]
      apply le_antisymm (csSup_le ⟨0, memZero _ _⟩ ?_) (le_csSup bdd (memZero _ _))
      rintro r ⟨f, _, hr⟩
      simp [hr, gap]
  · rw [form (κ := μ) (η := σ)]
    apply csSup_le ⟨0, memZero _ _⟩
    rintro r ⟨f, hf, hr⟩
    rw [hr]
    have h₁ := bound (κ := μ) (η := ν) f hf
    have h₂ := bound (κ := ν) (η := σ) f hf
    dsimp [gap] at *
    linarith
