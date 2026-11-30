import OMAStatements.S_mo_181400

open ContinuousLinearMap OMA.S_mo_181400
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  refine ⟨?_, i.isometry_iff_adjoint_comp_self.symm, ?_⟩
  · intro u du
    simp only [weakTimeDerivative, ContinuousLinearMap.comp_apply, adjoint_inner_left]
  · intro hproper
    by_contra! hinner
    have hi := i.isometry_iff_adjoint_comp_self.mpr
      (i.inner_map_map_iff_adjoint_comp_self.mp hinner)
    have hc := hi.isClosedEmbedding.isClosed_range
    rw [denseRange_iff_closure_range, hc.closure_eq, Set.range_eq_univ] at hd
    exact hproper hd
