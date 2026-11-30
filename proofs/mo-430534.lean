import OMAStatements.S_mo_430534

open Matrix OMA.S_mo_430534

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 7]
  refine ⟨A, B, by norm_num [A, Matrix.det_fin_two], by norm_num [B, Matrix.det_fin_two], ?_⟩
  have htri : ∀ i j : Fin 2, j < i → A i j = 0 ∧ B i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have h₁ : IsQZ A B 1 A B 1 := by
    simpa [IsQZ] using htri
  have h₂ : IsQZ A B (-1) (-A) (-B) 1 := by
    simpa [IsQZ] using htri
  have hval : objective 1 A B 1 ≠ objective (-1) (-A) (-B) 1 := by
    norm_num [objective, A, B, Fin.sum_univ_two, Matrix.one_apply]
  intro f
  by_cases h : objective 1 A B 1 = f A B
  · exact ⟨-1, -A, -B, 1, h₂, fun he => hval (h.trans he.symm)⟩
  · exact ⟨1, A, B, 1, h₁, h⟩
