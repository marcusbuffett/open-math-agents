import OMAStatements.S_mo_237409

open OMA.S_mo_237409

open scoped Quandles
open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_237409.main := by
  constructor
  · intro R X _ a
    refine ⟨{ act := hemiAct a
              invAct := fun x y => ((a x.2).symm y.1, x.2 ◃⁻¹ y.2)
              self_distrib := ?_
              left_inv := ?_
              right_inv := ?_ }, fun _ _ => rfl⟩
    · intro x y z
      apply Prod.ext
      · have h : a (x.2 ◃ y.2) = a x.2 * a y.2 * (a x.2)⁻¹ := a.map_act
        change a x.2 (a y.2 z.1) = a (x.2 ◃ y.2) (a x.2 z.1)
        rw [h]
        simp
      · exact Shelf.self_distrib
    · intro x y
      exact Prod.ext ((a x.2).symm_apply_apply y.1) (Rack.left_inv x.2 y.2)
    · intro x y
      exact Prod.ext ((a x.2).apply_symm_apply y.1) (Rack.right_inv x.2 y.2)
  · intro N G _ _ φ
    have h (x y : N ⋊[φ] G) :
        inr x.right * y * (inr x.right)⁻¹ = groupHemiAct φ x y := by
      apply SemidirectProduct.ext <;> simp [groupHemiAct]
    refine ⟨h, ⟨?_, ?_⟩⟩
    · intro ha n y
      have hc : (inl n : N ⋊[φ] G) * y * (inl n)⁻¹ = y := by
        simpa [groupHemiAct] using ha (inl n) y
      change inl n * y = y * inl n
      calc
        inl n * y = (inl n * y * (inl n)⁻¹) * inl n := by simp [mul_assoc]
        _ = y * inl n := by rw [hc]
    · intro ha x y
      rw [← h]
      have hc := (ha x.left (inr x.right * y * (inr x.right)⁻¹)).eq
      conv_lhs => rw [← inl_left_mul_inr_right x, mul_inv_rev]
      calc
        inl x.left * inr x.right * y * ((inr x.right)⁻¹ * (inl x.left)⁻¹) =
            (inl x.left * (inr x.right * y * (inr x.right)⁻¹)) * (inl x.left)⁻¹ := by
              simp only [mul_assoc]
        _ = inr x.right * y * (inr x.right)⁻¹ := by rw [hc]; simp [mul_assoc]
