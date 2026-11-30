import OMAStatements.S_mo_292758

open Matrix OMA.S_mo_292758

theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K hK n A
  let e := compRingEquiv (Fin n) (Fin 2) K
  let D : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) :=
    diagonal fun _ => j K
  let J := e D
  change J * J = -1 ∧ (∀ i, J i i = 0) ∧ Jᵀ = -J ∧
    (A * quaternionAdjoint A = 1 ↔ e A * J * (e A)ᵀ = J)
  have hj : j K * j K = -1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [j, Matrix.mul_apply, Fin.sum_univ_two]
  have hjt : (j K)ᵀ = -j K := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [j]
  have hDD : D * D = -1 := by
    simp [D, Matrix.diagonal_mul_diagonal, hj, ← Matrix.diagonal_neg,
      Matrix.diagonal_one]
  have hJJ : J * J = -1 := by
    simp [J, ← map_mul, hDD]
  refine ⟨hJJ, ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩
    change D i i k k = 0
    simp only [D, Matrix.diagonal_apply_eq]
    fin_cases k <;> simp [j]
  · change (comp _ _ _ _ K D)ᵀ = -J
    rw [Matrix.transpose_comp]
    have he : (Dᵀ.map (·ᵀ)) = -D := by
      ext i k : 1
      by_cases hik : i = k <;> simp [D, hik, hjt]
    rw [he]
    exact e.map_neg D
  · have hadj : quaternionAdjoint A = (-D) * Aᵀ.map (·ᵀ) * D := by
      ext i k : 1
      simp only [quaternionAdjoint, Matrix.map_apply, Matrix.transpose_apply, quaternionConj]
      simp only [D, Matrix.diagonal_neg, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.map_apply, Matrix.transpose_apply]
    have hcomp : e (Aᵀ.map (·ᵀ)) = (e A)ᵀ := rfl
    rw [← e.injective.eq_iff, map_mul, map_one, hadj, map_mul, map_mul, map_neg, hcomp]
    change e A * (-J * (e A)ᵀ * J) = 1 ↔ e A * J * (e A)ᵀ = J
    have hnormalize : e A * (-J * (e A)ᵀ * J) = -(e A * J * (e A)ᵀ * J) := by
      simp only [neg_mul, mul_neg, Matrix.mul_assoc]
    rw [hnormalize]
    constructor
    · intro h
      have he : (e A * J * (e A)ᵀ) * J = -1 := neg_eq_iff_eq_neg.mp h
      have hm := congrArg (fun M => M * J) he
      change ((e A * J * (e A)ᵀ) * J) * J = (-1) * J at hm
      rw [Matrix.mul_assoc (e A * J * (e A)ᵀ), hJJ, mul_neg, mul_one, neg_mul,
        one_mul, neg_inj] at hm
      exact hm
    · intro h
      rw [h, hJJ, neg_neg]
