import OMAStatements.S_mo_256621
import Mathlib

open OMA.S_mo_256621 WithLp LinearPMap

private noncomputable def inclusion : ℝ →L[ℝ] Target :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ)

private theorem incl_apply (x : ℝ) : inclusion x = toLp 2 (x, 0) := rfl

private theorem closedRestriction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (D : Submodule ℝ E)
    (hD : IsClosed (D : Set E)) : (A.toPMap D).IsClosed := by
  have heq : ((A.toPMap D).graph : Set (E × E)) =
      (Prod.fst ⁻¹' (D : Set E)) ∩ {p | A p.1 = p.2} := by
    ext p
    rcases p with ⟨x, y⟩
    simp [LinearPMap.mem_graph_iff]
  rw [LinearPMap.IsClosed, heq]
  exact (hD.preimage continuous_fst).inter (isClosed_eq
    (A.continuous.comp continuous_fst) continuous_snd)

private theorem closureOfClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E →ₗ.[ℝ] E} (hA : A.IsClosed) : A.closure = A := by
  apply LinearPMap.eq_of_eq_graph
  rw [← hA.isClosable.graph_closure_eq_closure_graph, hA.submodule_topologicalClosure_eq]

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  have hid : inclusion.adjoint.comp inclusion = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change inclusion.adjoint (inclusion x) = x
    have h := ContinuousLinearMap.adjoint_inner_right inclusion (1 : ℝ) (inclusion x)
    simpa [incl_apply, WithLp.prod_inner_apply] using h
  refine ⟨inclusion, ?_, hid, ?_, ?_⟩
  · intro x y heq
    exact congrArg (fun p : Target => (ofLp p).1) heq
  · rw [hid]
    let id := ContinuousLinearMap.id ℝ ℝ
    have hclosed : (id.toPMap ⊤).IsClosed := closedRestriction id ⊤ isClosed_univ
    refine ⟨hclosed.isClosable, ?_⟩
    change IsSelfAdjoint (id.toPMap ⊤).closure
    rw [closureOfClosed hclosed, LinearPMap.isSelfAdjoint_def,
      id.toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) dense_univ]
    rw [show id.adjoint = id from ContinuousLinearMap.adjoint_id]
  · rintro ⟨_, hsa⟩
    have hrange : (inclusion.toLinearMap.range : Set Target) = {p | (ofLp p).2 = 0} := by
      ext p
      constructor
      · rintro ⟨a, rfl⟩
        rfl
      · intro hp
        refine ⟨(ofLp p).1, ?_⟩
        change inclusion (ofLp p).1 = p
        rw [incl_apply]
        exact congrArg (toLp 2) (Prod.ext rfl hp.symm)
    have hclosedRange : IsClosed (inclusion.toLinearMap.range : Set Target) := by
      rw [hrange]
      exact isClosed_eq (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)) continuous_const
    rw [closureOfClosed (closedRestriction _ _ hclosedRange)] at hsa
    have hd := hsa.dense_domain
    have hall := hclosedRange.closure_eq ▸ hd.closure_eq
    have hmem : toLp 2 ((0 : ℝ), (1 : ℝ)) ∈ (inclusion.toLinearMap.range : Set Target) :=
      hall.symm ▸ Set.mem_univ _
    rw [hrange] at hmem
    exact one_ne_zero hmem
