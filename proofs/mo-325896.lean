import OMAStatements.S_mo_325896
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ _ p _ _
  dsimp only
  have hrelation : (C ((X : Polynomial k) ^ p) + X : Polynomial (Polynomial k)) =
      X - C (-(X ^ p)) := by
    rw [map_neg, sub_neg_eq_add, add_comm]
  have hJ : Ideal.span ({C ((X : Polynomial k) ^ p) + X} : Set (Polynomial (Polynomial k))) =
      Ideal.span {X - C (-(X ^ p))} := congrArg (fun r => Ideal.span {r}) hrelation
  refine ⟨(Ideal.quotientEquivAlgOfEq k hJ).trans
    ((quotientSpanXSubCAlgEquiv (-(X ^ p : Polynomial k))).restrictScalars k), ?_, ?_⟩
  · simp
  · simp
