import OMAStatements.S_mo_172512
import Mathlib

open LinearMap TensorProduct
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro R _ _ m n _ A
  let U := Fin m → R
  let V := Fin n → R
  let f : V →ₗ[R] U := A.mulVecLin
  let g : U →ₗ[R] V := A.transpose.mulVecLin
  let B := (f.rTensor V).coprod (g.lTensor U)
  let M := U ⧸ range f
  let N := V ⧸ range g
  let Q := (U ⊗[R] V) ⧸ range B
  let qf := (range f).mkQ
  let qg := (range g).mkQ
  let T := TensorProduct.map qf qg
  change Module.annihilator R Q = Module.annihilator R (M ⊗[R] N) ∧
    Module.annihilator R M ⊔ Module.annihilator R N ≤ Module.annihilator R Q ∧
    ((∃ q : N →ₗ[R] R, Function.Surjective q) →
      Module.annihilator R Q = Module.annihilator R M)
  have hf : Function.Exact f qf := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hg : Function.Exact g qg := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hfs : Function.Surjective qf := Submodule.mkQ_surjective _
  have hgs : Function.Surjective qg := Submodule.mkQ_surjective _
  have hker : range B = ker T := by
    dsimp only [B]
    rw [range_coprod, sup_comm]
    exact (TensorProduct.map_ker hf hfs hg hgs).symm
  let e : Q ≃ₗ[R] M ⊗[R] N :=
    (Submodule.quotEquivOfEq _ _ hker).trans
      (T.quotKerEquivOfSurjective (TensorProduct.map_surjective hfs hgs))
  have hm : Module.annihilator R M ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [smul_tmul', hr, zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hn : Module.annihilator R N ≤ Module.annihilator R (M ⊗[R] N) := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [← tmul_smul, hr, tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  refine ⟨e.annihilator_eq, ?_, ?_⟩
  · rw [e.annihilator_eq]
    exact sup_le hm hn
  · rintro ⟨q, hq⟩
    rw [e.annihilator_eq]
    apply le_antisymm _ hm
    let p : M ⊗[R] N →ₗ[R] M := (TensorProduct.rid R M).toLinearMap.comp
      (TensorProduct.map LinearMap.id q)
    have hp : Function.Surjective p :=
      (TensorProduct.rid R M).surjective.comp (TensorProduct.map_surjective Function.surjective_id hq)
    exact LinearMap.annihilator_le_of_surjective p hp
