import OMAStatements.S_mo_394858

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  let a : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have hirr := irrational_sqrt_two
  have hind : LinearIndependent ℚ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = 0 := by
      simpa [a, Fin.sum_univ_two, Rat.smul_def] using hc
    have ht : c 1 = 0 := by
      by_contra hne
      apply hirr
      use -(c 0) / c 1
      rw [Rat.cast_div, Rat.cast_neg, div_eq_iff (by exact_mod_cast hne)]
      linarith
    have hs : c 0 = 0 := by exact_mod_cast (show (c 0 : ℝ) = 0 by simpa [ht] using he)
    fin_cases i <;> assumption
  have halg (i : Fin 2) : IsAlgebraic ℚ (a i) := by
    apply IsIntegral.isAlgebraic
    fin_cases i
    · simpa [a] using (isIntegral_one : IsIntegral ℚ (1 : ℝ))
    · change IsIntegral ℚ (Real.sqrt 2)
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [Real.sq_sqrt (by positivity)]
      exact isIntegral_algebraMap (x := (2 : ℚ))
  have hf := h 2 (by decide) a (1 / 2) hind halg (by norm_num)
  let g : ℚ → Fin 2 → ℚ := fun s => ![1, s]
  have hginj : Function.Injective g := by
    intro x y he
    exact congrFun he 1
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hirr
  apply ((Set.infinite_image_iff hginj.injOn).mpr hinf).not_finite
  refine hf.subset ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : |Real.sqrt 2 - (s : ℝ)| < 1 / (s.den : ℝ) ^ 2 := hs
  refine ⟨s.den, ![(s.den : ℤ), s.num], s.den_pos, ?_⟩
  have he : (1 : ℝ) + 1 / ((2 : ℕ) : ℝ) + 1 / 2 = (2 : ℕ) := by norm_num
  intro i
  rw [he, Real.rpow_natCast]
  fin_cases i
  · have hd : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
    constructor
    · change (↑(1 : ℚ) : ℝ) = (↑(s.den : ℤ) : ℝ) / (s.den : ℝ)
      simp [hd]
    · change |(1 : ℝ) - (↑(1 : ℚ) : ℝ)| ≤ _
      simp
  · exact ⟨Rat.cast_def s, hs'.le⟩
