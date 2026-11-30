import OMAStatements.S_mo_251385

open Order OMA.S_mo_251385

theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  have hext (f g : SupHom A B) : extend (f ⊔ g) = extend f ⊔ extend g := by
    ext x
    induction x using WithBot.recBotCoe
    · change (⊥ : B) = ⊥ ⊔ ⊥
      simp
    · rfl
  have hsum (f : SupHom A B) (a : A) (p : Decomposition a) :
      f a = extend f p.val.1 ⊔ extend f p.val.2 := by
    change extend f (a : WithBot A) = _
    exact (congrArg (extend f) p.property.symm).trans (map_sup (extend f) _ _)
  have hmono (f g : SupHom A B) : Monotone (meetValue f g) := by
    intro a b hab
    refine le_iInf fun p => ?_
    let q : Decomposition a := ⟨((a : WithBot A) ⊓ p.val.1, (a : WithBot A) ⊓ p.val.2), by
      change ((a : WithBot A) ⊓ p.val.1) ⊔ ((a : WithBot A) ⊓ p.val.2) = (a : WithBot A)
      rw [← inf_sup_left, p.property, inf_eq_left.mpr (WithBot.coe_le_coe.mpr hab)]⟩
    exact (iInf_le _ q).trans (sup_le_sup (OrderHomClass.monotone (extend f) inf_le_right) (OrderHomClass.monotone (extend g) inf_le_right))
  let meet (f g : SupHom A B) : SupHom A B :=
    ⟨meetValue f g, fun a b => by
      apply le_antisymm
      · change (⨅ p : Decomposition (a ⊔ b), extend f p.val.1 ⊔ extend g p.val.2) ≤
          (⨅ p : Decomposition a, extend f p.val.1 ⊔ extend g p.val.2) ⊔
            ⨅ p : Decomposition b, extend f p.val.1 ⊔ extend g p.val.2
        rw [iInf_sup_eq]
        refine le_iInf fun p => ?_
        rw [sup_iInf_eq]
        refine le_iInf fun q => ?_
        let r : Decomposition (a ⊔ b) := ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), by
          change (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2) = ((a ⊔ b : A) : WithBot A)
          rw [sup_sup_sup_comm, p.property, q.property, WithBot.coe_sup]⟩
        refine (iInf_le _ r).trans_eq ?_
        change extend f (p.val.1 ⊔ q.val.1) ⊔ extend g (p.val.2 ⊔ q.val.2) = _
        rw [map_sup, map_sup, sup_sup_sup_comm]
      · exact sup_le ((hmono f g) le_sup_left) ((hmono f g) le_sup_right)⟩
  refine ⟨meet, fun _ _ _ => rfl, ?_, ?_⟩
  · intro f g
    refine ⟨?_, ?_⟩
    · constructor
      · intro a
        refine iInf_le_of_le (⟨(↑a, ⊥), by simp⟩ : Decomposition a) ?_
        change f a ⊔ ⊥ ≤ f a
        simp
      · intro a
        refine iInf_le_of_le (⟨(⊥, ↑a), by simp⟩ : Decomposition a) ?_
        change ⊥ ⊔ g a ≤ g a
        simp
    · intro v hv a
      have hle (w : SupHom A B) (h : v ≤ w) (x : WithBot A) : extend v x ≤ extend w x := by
        induction x using WithBot.recBotCoe
        · exact le_rfl
        · exact h _
      exact le_iInf fun p => (hsum v a p).le.trans (sup_le_sup (hle f hv.1 _) (hle g hv.2 _))
  · intro f g h
    ext a
    change h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold meetValue
    rw [sup_iInf_eq, hext h f, hext h g]
    congr 1
    funext p
    change h a ⊔ (extend f p.val.1 ⊔ extend g p.val.2) =
      (extend h p.val.1 ⊔ extend f p.val.1) ⊔ (extend h p.val.2 ⊔ extend g p.val.2)
    rw [hsum h a p, sup_sup_sup_comm]
