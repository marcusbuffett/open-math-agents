import OMAStatements.S_mo_474082

open Set OMA.S_mo_474082

theorem OMA.solution : type_of% @OMA.S_mo_474082.main := by
  intro a b c _ _
  constructor
  · intro S stable f g agree
    funext x
    apply stable
    intro hne
    have hxb : ¬ x.val < b := by
      intro hlt
      exact hne (agree x (Or.inl ⟨x.property.1, hlt.le⟩))
    exact hne (agree x (Or.inr ⟨le_of_not_gt hxb, x.property.2⟩))
  · constructor
    · intro h x
      let f := Covered a b c
      have heq : f = fun _ => True :=
        h Prop f (fun _ => True) (fun y hy => propext ⟨fun _ => trivial, fun _ => hy⟩)
      exact (congrFun heq x).mpr trivial
    · intro cover S f g agree
      exact funext (fun x => agree x (cover x))
