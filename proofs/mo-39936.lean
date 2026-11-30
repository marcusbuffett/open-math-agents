import OMAStatements.S_mo_39936
import Mathlib

open CategoryTheory OMA.S_mo_39936

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, fun f hf => ?_⟩
  let := p.epi
  exact Iso.ext ((cancel_epi p.quotient).mp (hf.trans he.symm))
