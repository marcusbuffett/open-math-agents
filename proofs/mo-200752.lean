import OMAStatements.S_mo_200752

open TensorProduct
open scoped TensorProduct BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  classical
  have hcoe : coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
    let e := (TensorProduct.comm K U (Module.Dual K U)).trans (dualTensorHomEquiv K U U)
    apply e.injective
    have h {ι' : Type} [Fintype ι'] (b' : Module.Basis ι' K U) :
        e (∑ i, b' i ⊗ₜ[K] b'.coord i) = LinearMap.id := by
      ext u
      simp only [map_sum, LinearMap.sum_apply, LinearMap.id_apply]
      change (∑ i, dualTensorHom K U U (b'.coord i ⊗ₜ[K] b' i) u) = u
      simpa only [dualTensorHom_apply, Module.Basis.coord_apply] using b'.sum_repr u
    rw [coevaluation_apply_one, h, h]
  rw [hcoe, TensorProduct.tmul_sum]
  simp only [map_sum, assoc_symm_tmul, map_tmul, LinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  generalize f (x ⊗ₜ[K] b i) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp
  | add a c ha hc => simpa only [add_tmul, map_add] using congrArg₂ (· + ·) ha hc
