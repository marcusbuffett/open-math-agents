import OMAStatements.S_mo_44893

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  let F : Type ⥤ Type := yoneda ⋙ ((evaluation (Type)ᵒᵖ (Type)).obj (Opposite.op Bool))
  have hc := isColimitOfPreserves F (Types.binaryCoproductColimit PUnit PUnit)
  let mixed : (Bool : Type) ⟶ (PUnit ⊕ PUnit : Type) :=
    ↾fun b => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit
  obtain ⟨⟨j⟩, f, hf⟩ := Types.jointly_surjective_of_isColimit hc mixed
  cases j with
  | left =>
    have bad := ConcreteCategory.congr_hom hf true
    change Sum.inl _ = Sum.inr PUnit.unit at bad
    cases bad
  | right =>
    have bad := ConcreteCategory.congr_hom hf false
    change Sum.inr _ = Sum.inl PUnit.unit at bad
    cases bad
