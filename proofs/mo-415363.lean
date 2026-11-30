import OMAStatements.S_mo_415363

open OMA.S_mo_415363
open scoped BigOperators

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  constructor
  · intro C _ X h
    let Total := Σ Y : C, Y ⟶ X
    obtain ⟨Y, _, i, _, _⟩ := h X (Set Total) (fun _ => 𝟙 X)
    exact Function.cantor_injective (fun s => (⟨Y, i.symm s⟩ : Total))
      (fun _ _ h => i.symm.injective (Sigma.mk.inj_iff.mp h).2.eq)
  · intro A Y' f'
    let X := op (PUnit : Type _)
    let Y := op Y'
    let f : A ⟶ Y := (↾fun y => (f' y).unop PUnit.unit).op
    let i : (Y ⟶ X) ≃ Y' :=
      { toFun := fun a => a.unop PUnit.unit
        invFun := fun y => (↾fun _ => y).op
        left_inv := by
          intro a
          apply Quiver.Hom.unop_inj
          apply ConcreteCategory.hom_ext _ _
          intro x
          cases x
          rfl
        right_inv := fun _ => rfl }
    refine ⟨Y, f, i, ?_, ?_⟩
    · intro a
      apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext _ _
      intro x
      cases x
      rfl
    · intro Z g v' hv
      let v : Y ⟶ Z := (↾fun z => i (v' ((↾fun _ => z).op))).op
      have h₁ : f ≫ v = g := by
        apply Quiver.Hom.unop_inj
        apply ConcreteCategory.hom_ext _ _
        intro z
        exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop
          (hv ((↾fun _ => z).op))) PUnit.unit
      have h₂ (a : Z ⟶ X) : v' a = v ≫ a := by
        apply i.injective
        change i (v' a) = i (v' ((↾fun _ => a.unop PUnit.unit).op))
        congr 2
      refine ⟨v, ⟨h₁, h₂⟩, ?_⟩
      intro w hw
      apply Quiver.Hom.unop_inj
      apply ConcreteCategory.hom_ext _ _
      intro z
      exact (congrArg i (hw.2 ((↾fun _ => z).op))).symm
