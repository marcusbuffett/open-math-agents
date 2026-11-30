import OMAStatements.S_mo_349838

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  have necessary (f : ℝ → ℝ)
      (hf : ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0) :
      (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0 := by
    simpa using hf 0
  have sufficient
      (hθ : (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0)
      (h : ℕ) :
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * (1 : ℝ)) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_mul_const, hθ, zero_mul]
  have hone : (fun _ : ℝ => (1 : ℝ)) ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num at this
  constructor
  · refine ⟨?_, fun h => ⟨fun _ => 1, fun _ => rfl, contDiff_const, hone, sufficient h⟩⟩
    rintro ⟨f, _, _, _, hf⟩
    exact necessary f hf
  · refine ⟨?_, fun h => ⟨fun _ => 1, fun _ => rfl, analyticOnNhd_const, hone, sufficient h⟩⟩
    rintro ⟨f, _, _, _, hf⟩
    exact necessary f hf
