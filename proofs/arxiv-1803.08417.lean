import OMAStatements.S_arxiv_1803_08417

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08417.main := by
  intro A R G _ _ _ _ _ _ _ _ _ grade _ _
  let I := FixedPoints.subalgebra A R G
  have invariant : Algebra.IsInvariant I R G := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let : Algebra.IsIntegral I R := Algebra.IsInvariant.isIntegral I R G
  let : Algebra.FiniteType I R := Algebra.FiniteType.of_restrictScalars_finiteType A I R
  have finite : Module.Finite I R := Algebra.IsIntegral.finite
  exact ⟨finite, ⟨fg_of_fg_of_fg A I R Algebra.FiniteType.out (Module.finite_def.mp finite)
    Subtype.val_injective⟩⟩
