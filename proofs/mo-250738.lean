import OMAStatements.S_mo_250738

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  constructor
  · intro u
    have h (z : ℝ) : Integrable (fun x : ℝ => min 1 ((u * x) ^ 2)) (Measure.dirac z) :=
      integrable_dirac (by simp)
    rw [integral_add_measure (h 1) (h (-1)), integral_dirac, integral_dirac]
    simp [two_mul]
  constructor
  · intro u
    linarith [min_le_left (1 : ℝ) (u ^ 2)]
  · intro Ω _ μ f hf
    let S := {x | |f x| ≤ 1}
    have hs : MeasurableSet S := measurableSet_le hf.abs measurable_const
    have hsc : Sᶜ = {x | 1 < |f x|} := by ext; simp [S]
    rw [← lintegral_add_compl _ hs, ← hsc]
    congr 1
    · apply setLIntegral_congr_fun hs
      intro x hx
      have ha : |f x| ≤ 1 := hx
      change ENNReal.ofReal (min 1 (f x ^ 2)) = ENNReal.ofReal (f x ^ 2)
      rw [min_eq_right]
      nlinarith [abs_nonneg (f x), sq_abs (f x)]
    · rw [← setLIntegral_one]
      apply setLIntegral_congr_fun hs.compl
      intro x hx
      have ha : 1 < |f x| := by simpa [S] using hx
      change ENNReal.ofReal (min 1 (f x ^ 2)) = 1
      rw [min_eq_left, ENNReal.ofReal_one]
      nlinarith [sq_abs (f x)]
