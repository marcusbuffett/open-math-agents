import OMAStatements.S_mo_278779

open OMA.S_mo_278779
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  constructor
  · intro E _ _ x y a h
    exact h a
  · intro a ha
    let x : ℝ × ℝ := (2, 1)
    let v : ℝ × ℝ := (1, -2)
    let y : ℝ × ℝ := a⁻¹ • v
    have hy : a • y = v := by
      simp [y, smul_smul, ha]
    refine ⟨x, y, ?_, ?_⟩
    · rw [hy]
      norm_num [x, v, Prod.norm_def, Real.norm_eq_abs, max_def]
    · intro h
      have hh : (a / 2) • y = (1 / 2 : ℝ) • v := by
        dsimp [y]
        rw [smul_smul]
        congr 1
        field_simp
      specialize h (a / 2)
      rw [hh] at h
      norm_num [x, v, Prod.norm_def, Real.norm_eq_abs, max_def] at h
