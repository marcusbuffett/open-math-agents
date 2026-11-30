import OMAStatements.S_mo_219089
import Mathlib

open OMA.S_mo_219089

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  let s := indexShift n k
  let e : {q : Equiv.Perm (ZMod n) // shiftProduct k q = p} ≃
      {r : Equiv.Perm (ZMod n) // r ^ 2 = p * s} :=
    { toFun := fun q => ⟨q.val * s, by
        rw [pow_two, ← mul_assoc]
        exact congrArg (· * s) q.property⟩
      invFun := fun r => ⟨r.val * s⁻¹, by
        change r.val * s⁻¹ * s * (r.val * s⁻¹) = p
        rw [mul_assoc r.val, inv_mul_cancel, mul_one, ← mul_assoc,
          ← pow_two, r.property, mul_inv_cancel_right]⟩
      left_inv := fun q => Subtype.ext (mul_inv_cancel_right q.val s)
      right_inv := fun r => Subtype.ext (inv_mul_cancel_right r.val s) }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩
