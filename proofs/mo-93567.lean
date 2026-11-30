import OMAStatements.S_mo_93567

open OMA.S_mo_93567
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro h B b α f hf hs
    apply h b α f hf
    intro i j g
    let P (j : ℕ) : Prop := ∀ g : i ⟶ j,
      IsPullback (B.map g) (α.app i) (α.app j) (A.map g)
    suffices h' : P j from h' g
    apply Nat.le_induction (m := i) (P := fun j _ => P j) ?_ ?_ j (leOfHom g)
    · intro g
      have hg : g = 𝟙 i := Subsingleton.elim _ _
      rw [hg, B.map_id, A.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    · intro n hn ih g
      have hg : g = homOfLE hn ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
      rw [hg, B.map_comp, A.map_comp]
      exact (ih _).paste_horiz (hs n)
  · intro h B b α f hf hα
    exact h B b α f hf fun n => hα (homOfLE (Nat.le_succ n))
