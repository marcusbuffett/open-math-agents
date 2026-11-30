import OMAStatements.S_mo_448440
import Mathlib

open OMA.S_mo_448440

theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ H hproper hret kG kH hG hH
  have extended : HasChain (kH + 1) G := ⟨H, hproper, hret, hH.1⟩
  exact Nat.lt_of_succ_le (hG.2 extended)
