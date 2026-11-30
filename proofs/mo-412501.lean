import OMAStatements.S_mo_412501
import Mathlib

open Polynomial OMA.S_mo_412501

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    exact ⟨(C u, C v), by simp [evaluate]⟩
  · intro a b s
    simp [evaluate, sectionAction, fiberAction]
  · rintro ⟨f, h, hequiv⟩
    let v : ℂ × ℂ := (0, 1)
    have hfixed : (f v).1 = (f v).1 + X * (f v).2 := by
      simpa [v, fiberAction, sectionAction] using congrArg Prod.fst (hequiv 1 0 v)
    have hz : X * (f v).2 = 0 := by
      calc
        X * (f v).2 = ((f v).1 + X * (f v).2) - (f v).1 := by ring
        _ = 0 := by rw [← hfixed, sub_self]
    have hq : (f v).2 = 0 := (mul_eq_zero.mp hz).resolve_left X_ne_zero
    have hone := congrArg Prod.snd (h v)
    simpa [evaluate, hq, v] using hone
