import OMAStatements.S_mo_312804

open OMA.S_mo_312804
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  refine ⟨?_, ?_⟩
  · constructor
    · intro X
      let h := Under.mkIdInitial (X := ⊤_ C)
      exact ⟨⟨⟨h.to X⟩, fun f => h.hom_ext f (h.to X)⟩⟩
    · intro X
      let t : X ⟶ Under.mk (𝟙 (⊤_ C)) :=
        Under.homMk (terminal.from X.right) (terminalIsTerminal.hom_ext _ _)
      exact ⟨⟨⟨t⟩, fun f => by ext; exact terminalIsTerminal.hom_ext _ _⟩⟩
  let e (X : Under (⊤_ C)) : (pointedSphere ⟶ X) ≃ ((⊤_ C) ⟶ X.right) :=
    { toFun := fun u => coprod.inr ≫ u.right
      invFun := fun p => Under.homMk (coprod.desc X.hom p) (by
        change coprod.inl ≫ coprod.desc X.hom p = X.hom
        exact coprod.inl_desc X.hom p)
      left_inv := by
        intro u
        ext
        change coprod.desc X.hom (coprod.inr ≫ u.right) = u.right
        apply coprod.hom_ext
        · rw [coprod.inl_desc]
          exact (Under.w u).symm
        · exact coprod.inr_desc _ _
      right_inv := by
        intro p
        change coprod.inr ≫ coprod.desc X.hom p = p
        exact coprod.inr_desc _ _ }
  refine ⟨e, ?_⟩
  intro X Y f u
  change coprod.inr ≫ (u.right ≫ f.right) = (coprod.inr ≫ u.right) ≫ f.right
  exact (Category.assoc _ _ _).symm
