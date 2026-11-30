import OMAStatements.S_mo_418855

open OMA.S_mo_418855 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_418855.main := by
  intro n hn ⟨B, hpos, hinv⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    exact Nat.zero_ne_one h'
  let N : Matrix (Fin n) (Fin n) ℝ := single i j 1
  let D : Matrix (Fin n) (Fin n) ℝ := single i i 1 - single j j 1
  let X : Tangent n := ⟨D, by
    change trace D = 0
    simp [D, trace_single_eq_same]⟩
  let Y : Tangent n := ⟨N, by
    change trace N = 0
    exact trace_single_eq_of_ne i j (1 : ℝ) hij⟩
  have hY : Y ≠ 0 := by
    intro h
    have h' : N i j = 0 := congrArg (fun Z : Tangent n => Z.val i j) h
    simp [N] at h'
  let g : SpecialLinearGroup (Fin n) ℤ := SpecialLinearGroup.transvection hij 1
  let r := SpecialLinearGroup.map (Int.castRingHom ℝ) g
  have hgl : r.val = 1 + N := by
    change (Int.castRingHom ℝ).mapMatrix g.val = _
    rw [show g.val = 1 + single i j (1 : ℤ) from rfl, map_add, map_one,
      RingHom.mapMatrix_apply, Matrix.map_single _ _ _ (Int.castRingHom ℝ), map_one]
  have hgr : (r⁻¹).val = 1 - N := by
    change ((SpecialLinearGroup.map (Int.castRingHom ℝ) g)⁻¹).val = _
    rw [← map_inv, show g⁻¹ = SpecialLinearGroup.transvection hij (-1) from
      SpecialLinearGroup.transvection_inv hij 1]
    change (Int.castRingHom ℝ).mapMatrix (1 + single i j (-1 : ℤ)) = _
    rw [map_add, map_one, RingHom.mapMatrix_apply,
      Matrix.map_single _ _ _ (Int.castRingHom ℝ), map_neg, map_one,
      ← Matrix.single_neg, sub_eq_add_neg]
  have hNN : N * N = 0 := by simp [N, hij.symm]
  have hND : N * D = -N := by simp [N, D, mul_sub, hij.symm]
  have hDN : D * N = N := by simp [N, D, sub_mul, hij.symm]
  have hx : isotropy g X = X - (2 : ℝ) • Y := by
    apply Subtype.ext
    change r.val * D * (r⁻¹).val = D - (2 : ℝ) • N
    rw [hgl, hgr, add_mul, one_mul, hND, ← sub_eq_add_neg]
    simp only [sub_mul, mul_sub, mul_one, hDN, hNN, sub_zero]
    module
  have hy : isotropy g Y = Y := by
    apply Subtype.ext
    change r.val * N * (r⁻¹).val = N
    rw [hgl, hgr, add_mul, one_mul, hNN, add_zero, mul_sub, mul_one, hNN, sub_zero]
  have he := hinv g X Y
  rw [hx, hy, map_sub, map_smul] at he
  have hp := hpos Y hY
  change B X Y - 2 * B Y Y = B X Y at he
  linarith
