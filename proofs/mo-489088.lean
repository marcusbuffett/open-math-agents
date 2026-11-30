import OMAStatements.S_mo_489088

open scoped ComplexOrder
open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hadj a _
  constructor
  · intro x h
    let u := D ⟨a • (x : E), h⟩
    let v := a • D x
    have hclosed : IsClosed {y : E | inner A u y = inner A v y} :=
      isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
        (continuous_inner.comp (continuous_const.prodMk continuous_id))
    have hsub : (Q : Set E) ⊆ {y : E | inner A u y = inner A v y} := by
      intro y hy
      change inner A (D ⟨a • (x : E), h⟩) y = inner A (a • D x) y
      rw [hadj ⟨a • (x : E), h⟩ ⟨y, hy⟩, inner_op_smul_left,
        inner_op_smul_left, hadj x ⟨y, hy⟩]
    have heq (y : E) : inner A u y = inner A v y := by
      have hs := closure_minimal hsub hclosed
      rw [hQ.closure_eq] at hs
      exact hs (Set.mem_univ y)
    have hz : inner A (u - v) (u - v) = 0 := by
      rw [CStarModule.inner_sub_left, heq, sub_self]
    exact sub_eq_zero.mp ((inner_self (A := A) (x := u - v)).mp hz)
  · intro L
    let S : Submodule ℂ E := P.comap (L a).toLinearMap ⊓ P
    let first : S →ₗ[ℂ] P := ((L a).toLinearMap.comp S.subtype).codRestrict P
      (fun x => x.property.1)
    let second : S →ₗ[ℂ] P := S.inclusion inf_le_right
    refine ⟨D.comp first - (L a).toLinearMap.comp (D.comp second), fun _ => rfl, ?_⟩
    intro C hC
    ext x
    exact hC x
