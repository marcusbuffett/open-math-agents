import OMAStatements.S_mo_406386
import Mathlib

open OMA.S_mo_406386

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    exact (Ideal.Quotient.eq_zero_iff_mem).1 (by
      simpa [koszulEntry] using h ∅ {i})
  · intro h t s
    apply Ideal.Quotient.eq_zero_iff_mem.2
    unfold koszulEntry
    apply Submodule.sum_mem
    intro i _
    split
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact m.zero_mem
