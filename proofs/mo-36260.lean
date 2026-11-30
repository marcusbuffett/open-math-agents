import OMAStatements.S_mo_36260
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  classical
  intro p n m hp Q
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have sum_char (y : ZMod p) :
      (∑ a : ZMod p, ZMod.stdAddChar (a * y)) = if y = 0 then (p : ℂ) else 0 := by
    by_cases hy : y = 0
    · simp [hy, ZMod.card]
    · rw [if_neg hy]
      let ψ : AddChar (ZMod p) ℂ :=
        ZMod.stdAddChar.compAddMonoidHom {
          toFun a := a * y
          map_zero' := zero_mul y
          map_add' a b := add_mul a b y }
      change (∑ a, ψ a) = 0
      apply AddChar.sum_eq_zero_iff_ne_zero.mpr
      intro h
      have hh := DFunLike.congr_fun h 1
      apply hy
      apply ZMod.injective_stdAddChar
      simpa [ψ] using hh
  apply (eq_div_iff hp₀).2
  rw [Finset.sum_comm]
  simp only [sum_char, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_subtype]
