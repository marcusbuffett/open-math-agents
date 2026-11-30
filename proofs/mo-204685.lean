import OMAStatements.S_mo_204685

open OMA.S_mo_204685
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  let u : (ℤ × ℤ) →+ Coeff :=
    { toFun := fun a => Matrix.diagonal ![(a.1 : ℚ), (a.2 : ℚ)]
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      map_add' := by
        intro a b
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] }
  refine ⟨u, ?_⟩
  intro c hc ⟨f, hf⟩
  let g : ℤ × ℤ := (1, 0)
  let h : ℤ × ℤ := (0, 1)
  have he : c • (u g ⊗ₜ[ℤ] u h) = c • (u h ⊗ₜ[ℤ] u g) := by
    rw [hf, hf, add_comm g h]
    abel
  let entry (i : Fin 2) : Coeff →ₗ[ℤ] ℚ :=
    { toFun := fun a => a i i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let test : (Coeff ⊗[ℤ] Coeff) →ₗ[ℤ] ℚ :=
    (TensorProduct.lift (LinearMap.mul ℤ ℚ)).comp (TensorProduct.map (entry 0) (entry 1))
  have htest (A B : Coeff) : test (A ⊗ₜ[ℤ] B) = A 0 0 * B 1 1 := by
    simp only [test, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.mul_apply']
    rfl
  have hz := congrArg test he
  simp only [map_smul, htest] at hz
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  exact hcq (by simpa [u, g, h, Matrix.diagonal] using hz)
