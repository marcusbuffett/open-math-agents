import OMAStatements.S_mo_510737
import Mathlib

open OMA.S_mo_510737

open scoped BigOperators

private theorem transform_apply {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (r : ZMod n) :
    transform u r = ∑ j, ZMod.stdAddChar (j * r) * u j := by
  simp [transform, ZMod.dft_apply, smul_eq_mul]

private theorem transformed_twist {n : ℕ} [NeZero n] (c a l : ZMod n)
    (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    transform (twisted c X Y a) l =
      ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l := by
  simp only [transform_apply, twisted, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs =>
    rw [← Equiv.sum_comp (Equiv.addLeft j)]
  apply Finset.sum_congr rfl
  intro k _
  change ZMod.stdAddChar ((j + k) * l) * (ZMod.stdAddChar (j * (c * a)) * X i j *
      Y (a - i) (j + k - j)) = _
  simp only [add_sub_cancel_left, add_mul, mul_add, AddChar.map_add_eq_mul]
  ring

private noncomputable def leftEquiv (n : ℕ) [NeZero n] :
    Matrix (ZMod n) (ZMod n) ℂ ≃ Matrix (ZMod n) (ZMod n) ℂ where
  toFun := leftTransform
  invFun M i := ZMod.dft.symm (fun k => M (-k) (-k - i))
  left_inv X := by
    ext i j
    change ZMod.dft.symm (fun k => ZMod.dft (X (-k - (-k - i))) (- -k)) j = X i j
    simp
  right_inv M := by
    ext r s
    change ZMod.dft (ZMod.dft.symm (fun k => M (-k) (-k - (r - s)))) (-r) = M r s
    simp

private noncomputable def rightEquiv (n : ℕ) [NeZero n] :
    Matrix (ZMod n) (ZMod n) ℂ ≃ Matrix (ZMod n) (ZMod n) ℂ where
  toFun := rightTransform
  invFun M i := ZMod.dft.symm (fun k => M (i - k) (-k))
  left_inv X := by
    ext i j
    change ZMod.dft.symm (fun k => ZMod.dft (X (i - k - -k)) (- -k)) j = X i j
    simp
  right_inv M := by
    ext r s
    change ZMod.dft (ZMod.dft.symm (fun k => M (r - s - k) (-k))) (-s) = M r s
    simp

theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n _
  refine ⟨?_, transformed_twist, (leftEquiv n).bijective, (rightEquiv n).bijective, ?_⟩
  · intro ω hω
    have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
      convert Complex.isPrimitiveRoot_exp n (NeZero.ne n) using 1
      simpa using (ZMod.stdAddChar_coe (N := n) 1)
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hω
    have h : ZMod.stdAddChar (k : ZMod n) = ω := by
      simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] using hk
    refine ⟨(k : ZMod n), fun a j => ?_⟩
    rw [← h, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring_nf
  · intro X Y
    ext r s
    change transform (twisted 1 X Y (r - s)) s = _
    rw [transformed_twist, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.subLeft r)]
    apply Finset.sum_congr rfl
    intro i _
    simp [leftTransform, rightTransform]
