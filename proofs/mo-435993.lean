import OMAStatements.S_mo_435993
import Mathlib

open OMA.S_mo_435993

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ h a b c
  dsimp only
  intro x
  let B : Module.Basis (Fin p.natDegree) (ZMod 2) (AdjoinRoot p) := (AdjoinRoot.powerBasis' h).basis
  have h2 : (2 : AdjoinRoot p) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot p))]
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  let L : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun y => a * y ^ 2 + b * y
      map_add' := by
        intro y z
        change a * (y + z) ^ 2 + b * (y + z) = (a * y ^ 2 + b * y) + (a * z ^ 2 + b * z)
        linear_combination a * y * z * h2
      map_smul' := by
        intro t y
        have ht : t = 0 ∨ t = 1 := by revert t; decide
        rcases ht with rfl | rfl <;> simp }
  have hM : L.toMatrix B B = fun (i j : Fin p.natDegree) => (AdjoinRoot.modByMonicHom h
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) +
          b * AdjoinRoot.root p ^ (j : ℕ))).coeff i := by
    ext i j
    have hb : B j = AdjoinRoot.root p ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' h).basis_eq_pow j
    rw [LinearMap.toMatrix_apply, hb]
    have hL (y : AdjoinRoot p) : L y = a * y ^ 2 + b * y := rfl
    rw [hL, ← pow_mul, mul_comm (j : ℕ) 2]
    exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun _ _ _
  rw [← hM]
  change _ ↔ (L.toMatrix B B).mulVec (B.repr x) = B.repr c
  rw [LinearMap.toMatrix_mulVec_repr B B L x]
  constructor
  · intro hx
    rw [show L x = c from hx]
  · intro hx
    apply B.repr.injective
    ext i
    exact congr_fun hx i
