import OMAStatements.S_mo_405671
import Mathlib

open Nat.Partrec OMA.S_mo_405671

private lemma solvable_iff (b : Bool) : Solvable b ↔ b = true := by
  cases b <;> simp [Solvable, equation]

private lemma accepts_iff (c : Code) : (∃ n, accepts c n = true) ↔ (c.eval 0).Dom := by
  constructor
  · rintro ⟨n, hn⟩
    cases h : c.evaln n.natAbs 0 with
    | none => simp [accepts, h] at hn
    | some x => exact ((Code.evaln_complete.mpr ⟨n.natAbs, by simp [h]⟩ : x ∈ c.eval 0)).1
  · intro h
    have h' : (c.eval 0).get h ∈ c.eval 0 := ⟨h, rfl⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp h'
    exact ⟨k, by simpa [accepts, Option.isSome_iff_exists] using ⟨_, hk⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_405671.main := by
  classical
  constructor
  · intro P
    by_cases h : ∃ n, P n = true
    · exact ⟨true, (solvable_iff true).trans (by simp [h])⟩
    · exact ⟨false, (solvable_iff false).trans (by simp [h])⟩
  · rintro ⟨f, hf, hsol⟩
    apply ComputablePred.halting_problem 0
    refine ⟨Classical.decPred _, ?_⟩
    refine hf.of_eq fun c ↦ ?_
    have h := (solvable_iff (f c)).symm.trans ((hsol c).trans (accepts_iff c))
    cases hc : f c <;> simp_all
