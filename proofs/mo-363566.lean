import OMAStatements.S_mo_363566
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro E _ _ _ A B
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [A.convex.convexHull_eq, B.convex.convexHull_eq]
  let Bc : ProperCone ℝ E := ⟨B.closure, isClosed_closure⟩
  have hB : ProperCone.dual (innerₗ E).flip (Bc : Set E) =
      ProperCone.dual (innerₗ E).flip (B : Set E) := by
    ext x
    constructor
    · intro hx y hy
      exact hx (subset_closure hy)
    · intro hx y hy
      exact closure_minimal (fun z hz ↦ hx hz)
        (isClosed_Ici.preimage ((innerₗ E).continuous_of_isContPerfPair (x := x))) hy
  rw [← hB]
  change (A : Set E) = (ProperCone.dual (innerₗ E).flip (Bc : Set E) : Set E) ↔
    IsClosed (A : Set E) ∧ (Bc : Set E) = (ProperCone.dual (innerₗ E) (A : Set E) : Set E)
  constructor
  · intro h
    constructor
    · rw [h]
      exact ProperCone.isClosed _
    · rw [h, ProperCone.dual_dual_flip]
  · rintro ⟨hA, h⟩
    rw [h]
    let Ac : ProperCone ℝ E := ⟨A, hA⟩
    change (Ac : Set E) = (ProperCone.dual (innerₗ E).flip
      (ProperCone.dual (innerₗ E) (Ac : Set E) : Set E) : Set E)
    rw [ProperCone.dual_flip_dual]
