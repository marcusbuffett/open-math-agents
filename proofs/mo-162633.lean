import OMAStatements.S_mo_162633

open CategoryTheory CategoryTheory.Limits

private def P := Fin 4

private instance : PartialOrder P where
  le a b := a = b ∨ (a : Fin 4).val < 2 ∧ 2 ≤ (b : Fin 4).val
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr ⟨hab.1, hbc.2⟩
  le_antisymm a b hab hba := by
    rcases hab with hab | hab
    · exact hab
    rcases hba with hba | hba
    · exact hba.symm
    exact False.elim (by omega)

private theorem compareP (a b : P) :
    a ≤ b ↔ a = b ∨ (a : Fin 4).val < 2 ∧ 2 ≤ (b : Fin 4).val := Iff.rfl

private theorem rightEq {x y : P} (h : x ≤ y) (hy : (y : Fin 4).val < 2) : x = y := by
  rcases (compareP x y).mp h with h | h
  · exact h
  · omega

theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro h
  let a : P := (0 : Fin 4)
  let b : P := (1 : Fin 4)
  let x : P := (2 : Fin 4)
  let y : P := (3 : Fin 4)
  have hax : a ≤ x := Or.inr ⟨by decide, by decide⟩
  have hay : a ≤ y := Or.inr ⟨by decide, by decide⟩
  have hbx : b ≤ x := Or.inr ⟨by decide, by decide⟩
  have hby : b ≤ y := Or.inr ⟨by decide, by decide⟩
  have hba : ¬ b ≤ a := fun hb =>
    (show b ≠ a by exact (by decide : (1 : Fin 4) ≠ 0)) (rightEq hb (by decide))
  let X : Comma (𝟭 P) (𝟭 P) := ⟨a, x, homOfLE hax⟩
  let Y : Comma (𝟭 P) (𝟭 P) := ⟨a, y, homOfLE hay⟩
  let A : Comma (𝟭 P) (𝟭 P) := ⟨a, a, 𝟙 a⟩
  let fx : A ⟶ X := ⟨𝟙 a, homOfLE hax, Subsingleton.elim _ _⟩
  let fy : A ⟶ Y := ⟨𝟙 a, homOfLE hay, Subsingleton.elim _ _⟩
  let fan := BinaryFan.mk fx fy
  have hf : IsLimit fan := by
    refine BinaryFan.isLimitMk (fun s => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ _ _ _ => ?_)
    · have hl : s.pt.left ≤ a := leOfHom s.fst.left
      have hr₁ : s.pt.right ≤ x := leOfHom s.fst.right
      have hr₂ : s.pt.right ≤ y := leOfHom s.snd.right
      have hxy : x ≠ y := (by decide : (2 : Fin 4) ≠ 3)
      have hsmall : (s.pt.right : Fin 4).val < 2 := by
        rcases (compareP _ _).mp hr₁ with hx | hx
        · rcases (compareP _ _).mp hr₂ with hy | hy
          · exact (hxy (hx.symm.trans hy)).elim
          · rw [hx] at hy
            exact (show ¬ (x : Fin 4).val < 2 by decide) hy.1 |>.elim
        · exact hx.1
      have hh : s.pt.left ≤ s.pt.right := leOfHom s.pt.hom
      have heq := (rightEq hh hsmall).symm.trans (rightEq hl (by decide))
      exact ⟨homOfLE hl, homOfLE heq.le, Subsingleton.elim _ _⟩
    all_goals
      apply Comma.hom_ext <;> apply Subsingleton.elim
  let F := Comma.snd (𝟭 P) (𝟭 P)
  let : PreservesFiniteLimits F := h P P P (𝟭 P) (𝟭 P) inferInstance inferInstance inferInstance
  let hf' := BinaryFan.isLimitMapConeEquiv (F := F) (isLimitOfPreserves F hf)
  let other : BinaryFan (F.obj X) (F.obj Y) := BinaryFan.mk (homOfLE hbx) (homOfLE hby)
  exact hba (leOfHom (hf'.lift other))
