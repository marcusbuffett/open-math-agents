import OMAStatements.S_mo_187194

open OMA.S_mo_187194
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  have hrow (M : RowFinite ι R) (i : ι) (r : R) :
      rowAction M (Finsupp.single i r) = r • M i :=
    Finsupp.linearCombination_single _ _ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M N h
    funext i
    have hi := congrArg (fun f : Module.End R (ι →₀ R) => f (Finsupp.single i 1)) h
    simpa only [hrow, one_smul] using hi
  · intro f
    refine ⟨fun i => f (Finsupp.single i 1), Finsupp.lhom_ext ?_⟩
    intro i r
    rw [hrow, ← f.map_smul]
    simp
  · intro M N
    apply Finsupp.lhom_ext
    intro i r
    simp [hrow, smul_add]
  · intro M N
    apply Finsupp.lhom_ext
    intro i r
    simp [hrow, rowProduct]
  · apply Finsupp.lhom_ext
    intro i r
    simp [hrow]
