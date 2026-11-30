import OMAStatements.S_mo_297454

open OMA.S_mo_297454
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  constructor
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc
      2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2)) =
          2 * x / (√(1 + x ^ 2)) ^ 2 := by ring
      _ = 2 * x / (1 + x ^ 2) := by rw [Real.sq_sqrt (by positivity)]
  · exact Complex.ofReal_arctan x
