import OMAStatements.S_mo_510048

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ _
  constructor
  · rintro ⟨v, hv⟩
    let T : φ.PreGNS →ₗ[ℂ] H :=
      { toFun := fun b => π (φ.ofPreGNS b) v
        map_add' := by intro x y; simp
        map_smul' := by intro c x; simp }
    have normT (b : φ.PreGNS) : ‖T b‖ = ‖b‖ := by
      let a := φ.ofPreGNS b
      change ‖π a v‖ = ‖b‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), φ.preGNS_norm_def,
        Real.sq_sqrt]
      · rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
        change (⟪v, π (star a) (π a v)⟫_ℂ).re = (φ (star a * a)).re
        rw [hv (star a * a), map_mul]
        rfl
      · exact (RCLike.nonneg_iff.mp (φ.map_nonneg (star_mul_self_nonneg _))).1
    refine ⟨⟨T, normT⟩, fun a b => ?_⟩
    change π (φ.ofPreGNS (φ.leftMulMapPreGNS a b)) v = π a (π (φ.ofPreGNS b) v)
    simp only [PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS,
      map_mul]
    rfl
  · rintro ⟨T, hT⟩
    let e := φ.toPreGNS 1
    refine ⟨T e, fun a => ?_⟩
    rw [← hT a e, T.inner_map_map, φ.preGNS_inner_def]
    simp [e]
