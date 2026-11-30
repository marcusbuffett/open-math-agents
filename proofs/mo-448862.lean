import OMAStatements.S_mo_448862

open OMA.S_mo_448862
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev _ e N hsmul hpositive
  let F : ℂ → ℝ := fun z => ‖z‖ * N (e 1)
  have hvalue (m : M) : F (ev (e.symm m)) = N m := by
    have he : (e.symm m) • e 1 = m := by rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
    dsimp [F]
    rw [← hsmul, he]
  have hzero (z : ℂ) : F z = 0 ↔ z = 0 := by
    simp [F, mul_eq_zero, hpositive.ne']
  refine ⟨⟨F, ⟨⟨?_, ?_, hzero, ?_, ?_⟩, hvalue⟩, ?_⟩, ?_⟩
  · dsimp [F]
    fun_prop
  · intro z
    exact mul_nonneg (norm_nonneg _) hpositive.le
  · intro c z
    simp [F, mul_assoc]
  · intro z w
    dsimp [F]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hpositive.le
  · rintro G ⟨_, hG⟩
    funext z
    have h : ev (e.symm (e (algebraMap ℂ A z))) = z := by simp
    rw [← h, hG, hvalue]
  · intro m
    rw [← hvalue, hzero]
