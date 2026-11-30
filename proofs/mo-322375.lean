import OMAStatements.S_mo_322375

open scoped InnerProductSpace
open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_322375.main := by
  intro X K hK
  have innerReal (x y : ℝ) : ⟪x, y⟫_ℝ = y * x := rfl
  let L : Matrix X X (ℝ →L[ℝ] ℝ) := fun i j => K i j • 1
  have hL : L.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (K := L)).out 0 2).mpr
    constructor
    · ext i j
      have h := hK.isHermitian.apply
      rw [Matrix.conjTranspose_apply]
      change (star (K j i • (1 : ℝ →L[ℝ] ℝ))) 1 = _
      rw [star_smul, star_one]
      simpa [L] using h i j
    · intro v
      rw [Finsupp.sum_comm]
      simpa [L, innerReal, mul_comm, mul_left_comm, mul_assoc] using hK.2 v
  let _ : Fact L.PosSemidef := ⟨hL⟩
  let H := RKHS.OfKernel L
  have hkernel (x y : X) : RKHS.kerFun H y 1 x = K x y := by
    rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
    simp [L]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hkernel, ?_, ?_⟩
  · rw [← RKHS.kerFun_dense H]
    congr 1
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, 1, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, v, rfl⟩
      have hv : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · intro m n x y a b
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right, RKHS.kerFun_inner, hkernel, innerReal]
    ring
