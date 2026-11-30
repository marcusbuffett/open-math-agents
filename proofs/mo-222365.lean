import OMAStatements.S_mo_222365

open OMA.S_mo_222365

private theorem diagonal_R2 {K : Type} [Field K] (q : K) : R2 q q = 0 := by
  simp [R2]

theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  intro K _ q hB hA
  have hb (F : K → K) : eliminateB q F q = F q := by
    simp only [eliminateB, diagonal_R2, mul_zero, zero_mul, add_zero, solveB]
    rw [mul_div_cancel₀ _ hB]
    ring
  have ha (F : K → K) : eliminateA q F q = solveA q (F (2 * q ^ 2)) := by
    simp only [eliminateA, diagonal_R2, mul_zero, zero_mul, add_zero]
    dsimp [solveA]
    field_simp
    ring
  refine ⟨hb, ?_, by simp [step], ha, ?_⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hb, ih]
  · intro F
    have hsubst (h : F q = solveA q (F (2 * q ^ 2))) : eliminateA q F = step q F := by
      funext z
      simp only [eliminateA, step, ← h]
    constructor
    · intro h
      have he := congrFun h q
      rw [ha] at he
      rwa [hsubst he.symm] at h
    · intro h
      have he := congrFun h q
      simp only [step, diagonal_R2, mul_zero, zero_mul, add_zero] at he
      have he' : F q = solveA q (F (2 * q ^ 2)) := by
        apply (eq_div_iff hA).mpr
        linear_combination -he
      rwa [hsubst he']
