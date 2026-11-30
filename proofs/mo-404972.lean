import OMAStatements.S_mo_404972
import Mathlib

open OMA.S_mo_404972

theorem OMA.solution : type_of% @OMA.S_mo_404972.main := by
  intro R _ _
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro a b h
    exact congrFun h false
  · intro h
    obtain ⟨r, hr⟩ := h (fun b => if b then (1 : R) else 0)
    have h0 : r = 0 := congrFun hr false
    have h1 : r = 1 := congrFun hr true
    exact zero_ne_one (h0.symm.trans h1)
