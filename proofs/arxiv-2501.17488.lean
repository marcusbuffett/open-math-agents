import OMAStatements.S_arxiv_2501_17488

open scoped InnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_17488.main) := by
  intro h
  let f : ℝ → ℝ := fun x => 4 * Real.cos x + 4
  have hfd : ContDiff ℝ 2 f := ((contDiff_const (c := (4 : ℝ))).mul Real.contDiff_cos).add contDiff_const
  have hg : gradient f = fun x => -4 * Real.sin x := by
    funext x
    rw [gradient_eq_deriv']
    have hd := ((Real.hasDerivAt_cos x).const_mul (4 : ℝ)).add_const 4
    rw [hd.deriv]
    ring
  have hh (x : ℝ) : fderiv ℝ (gradient f) 0 x = -4 * x := by
    rw [hg, ← toSpanSingleton_deriv]
    have hd := (Real.hasDerivAt_sin 0).const_mul (-4 : ℝ)
    rw [hd.deriv]
    simp [mul_comm]
  have hmin := h ℝ (Set.Icc (-1 : ℝ) 1) f 0 0 0 0 0 0 1 (convex_Icc _ _)
    isCompact_Icc hfd (by norm_num) (by norm_num) (by simp)
  have h₁ : IsMinOn (fun x : ℝ => (1 / 2 : ℝ) * ‖x‖ ^ 2) (Set.Icc (-1) 1) 0 := by
    rw [isMinOn_iff]
    intro x _
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hg₀ : gradient f 0 = 0 := by simp [hg]
  dsimp only at hmin
  simp only [hg₀, sub_zero, map_zero, zero_add, inner_zero_left, mul_one] at hmin
  have h₂ := hmin.mp h₁
  have hbad := (isMinOn_iff.mp h₂) 1 (by norm_num)
  norm_num [hh, RCLike.inner_apply] at hbad
