import OMAStatements.S_mo_186038

open Set OMA.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨Set.Finite, ?_, ?_⟩
  · intro block x y hxy hOutside
    apply propext
    refine ⟨fun hx => (hx.union block.finite_toSet).subset ?_, fun hy => hy.subset hxy⟩
    intro i hi
    by_cases hin : i ∈ block
    · exact Or.inr hin
    · exact Or.inl ((hOutside i hin).mpr hi)
  · intro h
    have hEnd := h ∅ univ (empty_subset univ)
    exact infinite_univ (hEnd ▸ finite_empty)
