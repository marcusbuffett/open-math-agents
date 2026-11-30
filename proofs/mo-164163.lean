import OMAStatements.S_mo_164163

open Matrix OMA.S_mo_164163
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hB A D S
  have hq := hQ.inv
  have hqdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hAD : A * D = 1 := by
    dsimp [A, D]
    rw [← blockDiagonal_mul]
    simp only [mul_nonsing_inv _ hqdet]
    exact blockDiagonal_one
  have hDA : D * A = 1 := by
    dsimp [A, D]
    rw [← blockDiagonal_mul]
    simp only [nonsing_inv_mul _ hqdet]
    exact blockDiagonal_one
  have happly (v : Fin n × Fin k → ℝ) : D *ᵥ v = solveBlock Q v := by
    ext ⟨i, j⟩
    simp [D, solveBlock, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]
  have hD : D.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · change Dᴴ = D
      dsimp [D]
      rw [blockDiagonal_conjTranspose]
      simp only [hq.isHermitian.eq]
    · intro v hv
      let vj (j : Fin k) : Fin n → ℝ := fun i => v (i, j)
      rw [happly]
      have heq : star v ⬝ᵥ solveBlock Q v = ∑ j, star (vj j) ⬝ᵥ (Q⁻¹ *ᵥ vj j) := by
        simp only [dotProduct, Fintype.sum_prod_type_right, solveBlock, vj, Pi.star_apply]
      rw [heq]
      have hnonneg (j : Fin k) : 0 ≤ star (vj j) ⬝ᵥ (Q⁻¹ *ᵥ vj j) :=
        hq.posSemidef.dotProduct_mulVec_nonneg _
      have hex : ∃ j, vj j ≠ 0 := by
        by_contra! h
        apply hv
        funext ⟨i, j⟩
        exact congrFun (h j) i
      obtain ⟨j, hj⟩ := hex
      exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨j, Finset.mem_univ _, hq.dotProduct_mulVec_pos hj⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [S] using hD.conjTranspose_mul_mul_same (B := Bᵀ) hB
  · intro v
    rw [← happly, mulVec_mulVec, mulVec_mulVec]
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [Matrix.mul_assoc B D A, hDA, Matrix.mul_one,
      ← Matrix.mul_assoc A D Bᵀ, hAD, Matrix.one_mul]
    rw [← Matrix.mul_assoc B D Bᵀ]
    change fromBlocks A Bᵀ B 0 = fromBlocks A Bᵀ B (S + -S)
    rw [add_neg_cancel]
