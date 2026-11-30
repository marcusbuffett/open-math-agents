import OMAStatements.S_mo_225490

open Matrix OMA.S_mo_225490
open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n hr hn A
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcoeff :
      (blockDiagonal (fun _ : Fin n => A)).trace / (Fintype.card (Fin r × Fin n) : ℂ) =
        A.trace / (Fintype.card (Fin r) : ℂ) := by
    simp only [trace_blockDiagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    rw [mul_comm (n : ℂ), mul_div_mul_right _ _ hnC]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcoeff
  have htrace :
      traceFree (blockDiagonal (fun _ : Fin n => A)) =
        blockDiagonal (fun _ : Fin n => traceFree A) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases h : k = k'
    · subst k'
      simp [traceFree, hcoeff, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.blockDiagonal_apply]
    · simp [traceFree, Matrix.sub_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply, h]
  rw [htrace]
  let B := traceFree A
  let T := toEuclideanCLM (n := Fin r × Fin n) (𝕜 := ℂ) (blockDiagonal (fun _ : Fin n => B))
  rw [← l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg _) fun x => ?_
  let v (k : Fin n) : EuclideanSpace ℂ (Fin r) :=
    (EuclideanSpace.equiv (Fin r) ℂ).symm (fun j => x (j, k))
  have happly (i : Fin r) (k : Fin n) :
      (T x) (i, k) = (toEuclideanCLM (n := Fin r) (𝕜 := ℂ) B (v k)) i := by
    change ((blockDiagonal (fun _ : Fin n => B)) *ᵥ x) (i, k) = (B *ᵥ v k) i
    simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k]
    · simp [v, blockDiagonal_apply]
    · intro d _ hd
      simp [blockDiagonal_apply, Ne.symm hd]
    · simp
  have hsum (x : EuclideanSpace ℂ (Fin r × Fin n)) :
      ‖x‖ ^ 2 = ∑ k : Fin n, ∑ i : Fin r, ‖x (i, k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hsum, mul_pow, hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp_rw [happly, ← EuclideanSpace.norm_sq_eq]
  have hv : ‖v k‖ ^ 2 = ∑ i : Fin r, ‖x (i, k)‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [l2_opNorm_toEuclideanCLM] using (toEuclideanCLM (n := Fin r) (𝕜 := ℂ) B).le_opNorm (v k)) 2
