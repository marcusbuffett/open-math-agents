import OMAStatements.S_mo_466990

open scoped InnerProductSpace ZeroAtInfty
open ContinuousLinearMap InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeature test htest
  let E := C₀(X, ℝ)
  let T₀ : H →ₗ[ℝ] E :=
    { toFun := test
      map_add' := fun x y => by
        ext t
        change test (x + y) t = test x t + test y t
        simp [htest, inner_add_right]
      map_smul' := fun c x => by
        ext t
        change test (c • x) t = c * test x t
        simp [htest, real_inner_smul_right] }
  have hnorm (h : H) : ‖T₀ h‖ ≤ B * ‖h‖ := by
    change ‖(test h).toBCF‖ ≤ B * ‖h‖
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg _))).mpr
    intro x
    change ‖test h x‖ ≤ B * ‖h‖
    rw [htest]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfeature x) (norm_nonneg _))
  let T : H →L[ℝ] E := T₀.mkContinuous B hnorm
  let mean : StrongDual ℝ E →L[ℝ] H :=
    (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ H E ℝ).flip T)
  have hpair (μ : StrongDual ℝ E) (h : H) : ⟪mean μ, h⟫_ℝ = μ (test h) := by
    change ⟪(toDual ℝ H).symm (μ.comp T), h⟫_ℝ = μ (test h)
    exact toDual_symm_apply
  refine ⟨mean, hpair, ?_, ?_⟩
  · intro μ
    change ‖(toDual ℝ H).symm (μ.comp T)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (opNorm_comp_le μ T).trans
      (mul_le_mul_of_nonneg_left (T₀.mkContinuous_norm_le hB hnorm) (norm_nonneg _))
  · apply WeakBilin.continuous_of_continuous_eval
    intro l
    obtain ⟨h, rfl⟩ := (toDual ℝ H).surjective l
    change Continuous (fun μ : WeakDual ℝ E => ⟪h, mean μ.toStrongDual⟫_ℝ)
    simpa only [← real_inner_comm h, hpair, WeakDual.toStrongDual_apply]
      using WeakDual.eval_continuous (test h)
