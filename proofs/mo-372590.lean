import OMAStatements.S_mo_372590

open OMA.S_mo_372590
open scoped BigOperators

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hb⟩
    let e : M ≃ₗ[R] Module.Dual R M := LinearEquiv.ofBijective B hb
    exact ⟨e.rTensor M ≪≫ₗ Module.Invertible.linearEquiv R M⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Module.Invertible.bijective_curry e⟩
    intro x y
    change e (x ⊗ₜ[R] y) = e (y ⊗ₜ[R] x)
    rw [Module.Invertible.tmul_comm]
