import OMAStatements.S_mo_420301
import Mathlib

open OMA.S_mo_420301

theorem OMA.solution : type_of% @OMA.S_mo_420301.main := by
  classical
  intro V _ G _ d k hk hG
  cases k with
  | zero => omega
  | succ m =>
    let codeAt (v : V) : G.neighborSet v ≃ Fin d :=
      Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree v).trans (hG v))
    let code (c : Cycle G (m + 1)) : V × (Fin m → Fin d) :=
      (c.val 0, fun i ↦ codeAt (c.val i.castSucc)
        ⟨c.val i.succ, by simpa using c.property i.castSucc⟩)
    have hinj : Function.Injective code := by
      intro a b h
      apply Subtype.ext
      ext i
      induction i using Fin.induction with
      | zero => exact congrArg Prod.fst h
      | succ i ih =>
        let decode (v : V) (j : Fin d) : V := ((codeAt v).symm j).val
        have he := congrFun (congrArg Prod.snd h) i
        calc
          a.val i.succ = decode (a.val i.castSucc) ((code a).2 i) := by simp [decode, code]
          _ = decode (b.val i.castSucc) ((code b).2 i) := by rw [ih, he]
          _ = b.val i.succ := by simp [decode, code]
    let _ : Finite (Cycle G (m + 1)) := Finite.of_injective _ hinj
    calc
      _ ≤ Nat.card (Cycle G (m + 1)) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ ≤ Nat.card (V × (Fin m → Fin d)) := Nat.card_le_card_of_injective code hinj
      _ = _ := by simp [Nat.card_eq_fintype_card]
