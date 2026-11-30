import OMAStatements.S_mo_240195
import Mathlib

open scoped TensorProduct InnerProductSpace
open UniformSpace

private def asUniformEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E ≃ₗᵢ[ℂ] E) : E ≃ᵤ E :=
  ⟨u.toEquiv, u.isometry.uniformContinuous, u.symm.isometry.uniformContinuous⟩

private noncomputable def liftUnitary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E ≃ₗᵢ[ℂ] E) : Completion E ≃ₗᵢ[ℂ] Completion E := by
  let e := Completion.mapEquiv (asUniformEquiv u)
  have hc : Continuous e := e.continuous
  have he (x : E) : e x = (u x : Completion E) := Completion.mapEquiv_coe _ x
  have hadd (x y : Completion E) : e (x + y) = e x + e y := by
    exact Completion.induction_on₂ x y
      (isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
        ((hc.comp continuous_fst).add (hc.comp continuous_snd)))
      (fun a b => by
        change e ((a : Completion E) + b) = e a + e b
        rw [← Completion.coe_add, he, he, he, map_add, Completion.coe_add])
  have hsmul (c : ℂ) (x : Completion E) : e (c • x) = c • e x := by
    exact Completion.induction_on x
      (isClosed_eq (hc.comp (continuous_const_smul c)) (hc.const_smul c))
      (fun a => by
        change e (c • (a : Completion E)) = c • e a
        rw [← Completion.coe_smul, he, he, map_smul, Completion.coe_smul])
  have hnorm (x : Completion E) : ‖e x‖ = ‖x‖ := by
    exact Completion.induction_on x (isClosed_eq hc.norm continuous_norm)
      (fun a => by
        change ‖e a‖ = ‖(a : Completion E)‖
        simp [he])
  exact { e.toEquiv with map_add' := hadd, map_smul' := hsmul, norm_map' := hnorm }

private theorem liftUnitary_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E ≃ₗᵢ[ℂ] E) (x : E) :
    liftUnitary u (x : Completion E) = (u x : Completion E) :=
  Completion.mapEquiv_coe (asUniformEquiv u) x

theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro G H K _ _ _ _ _ _ _ ρ π
  dsimp only
  let A : G →* ((H ⊗[ℂ] K) ≃ₗᵢ[ℂ] (H ⊗[ℂ] K)) :=
    { toFun := fun g => TensorProduct.congrIsometry (ρ g) (π g)
      map_one' := by
        simp [LinearIsometryEquiv.one_def]
      map_mul' := by
        intro g h
        apply LinearIsometryEquiv.toLinearEquiv_inj.mp
        apply LinearEquiv.toLinearMap_inj.mp
        ext x y
        simp }
  let τ : G →* (Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (H ⊗[ℂ] K)) :=
    { toFun := fun g => liftUnitary (A g)
      map_one' := by
        ext x
        exact Completion.induction_on x
          (isClosed_eq (by fun_prop) continuous_id)
          (fun a => by change liftUnitary (A 1) a = _; simp [liftUnitary_coe])
      map_mul' := by
        intro g h
        ext x
        exact Completion.induction_on x
          (isClosed_eq (by fun_prop) (by fun_prop))
          (fun a => by
            change liftUnitary (A (g * h)) a = liftUnitary (A g) (liftUnitary (A h) a)
            simp [liftUnitary_coe]) }
  refine ⟨τ, ?_, ?_⟩
  · intro g x y
    change liftUnitary (A g) (↑(x ⊗ₜ[ℂ] y)) = _
    rw [liftUnitary_coe]
    simp [A]
  · intro U _ hU g
    refine ⟨⟨hU g, (τ g).injective.injOn, ?_⟩, ?_⟩
    · intro y hy
      refine ⟨τ g⁻¹ y, hU g⁻¹ hy, ?_⟩
      change (τ g * τ g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq]
    · intro x _ y _
      exact (τ g).inner_map_map x y
