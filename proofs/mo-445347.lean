import OMAStatements.S_mo_445347
import Mathlib

open OMA.S_mo_445347

theorem OMA.solution : type_of% @OMA.S_mo_445347.main := by
  intro D rev next hrev
  constructor
  · rintro ⟨color, hcolor⟩
    refine ⟨fun d => color (Quot.mk _ d), hcolor, ?_⟩
    intro d
    have h : (Quot.mk _ (rev d) : Face rev next) = Quot.mk _ (next d) :=
      Quot.sound (show next d = next (rev (rev d)) by rw [hrev])
    change color (Quot.mk _ (next d)) = !(color (Quot.mk _ d))
    rw [← h]
    exact hcolor d
  · rintro ⟨outgoing, hedge, hvertex⟩
    let color : Face rev next → Bool := Quot.lift outgoing (by
      intro a b hab
      change b = next (rev a) at hab
      rw [hab, hvertex, hedge, Bool.not_not])
    exact ⟨color, hedge⟩
