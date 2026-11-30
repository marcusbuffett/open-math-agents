import OMAStatements.S_mo_269372
import Mathlib

open TensorProduct WithConv OMA.S_mo_269372

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  have evalComponent (g : Module.Dual k H) (x : H) :
      (toConv f * toConv g) x = g (regularComponent k H f x) := by
    change LinearMap.mul' k k
      (TensorProduct.map f g (Coalgebra.comul x)) =
        g (TensorProduct.lid k H (TensorProduct.map f LinearMap.id (Coalgebra.comul x)))
    generalize (Coalgebra.comul x : H ⊗[k] H) = t
    induction t with
    | zero => simp
    | tmul a b => simp [smul_eq_mul]
    | add a b ha hb => simp only [map_add] at *; rw [ha, hb]
  constructor
  · let e := dualTensorHomEquiv k H H
    have rhs (x : H) : e (f ⊗ₜ[k] (1 : H)) x = f x • (1 : H) :=
      dualTensorHom_apply f x 1
    constructor
    · intro h x
      have he := congrArg (fun t => e t x) h
      simpa only [dualCoaction, LinearEquiv.apply_symm_apply, rhs, e] using he
    · intro h
      apply e.injective
      change e (e.symm (regularComponent k H f)) = e (f ⊗ₜ[k] (1 : H))
      rw [LinearEquiv.apply_symm_apply]
      ext x
      exact (h x).trans (rhs x).symm
  · constructor
    · intro h g
      apply WithConv.ext
      ext x
      change (toConv f * toConv g) x = g 1 * f x
      rw [evalComponent, h, map_smul, smul_eq_mul, mul_comm]
    · intro h x
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff k _).mp
      intro g
      have hx := congrArg (fun q : WithConv (Module.Dual k H) => q x) (h g)
      change (toConv f * toConv g) x = g 1 * f x at hx
      rw [evalComponent] at hx
      simp [hx, mul_comm]
