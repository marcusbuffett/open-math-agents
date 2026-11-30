import OMAStatements.S_mo_320771
import Mathlib

private def rows : Fin 3 → Fin 7 := ![0, 2, 4]

theorem OMA.solution : type_of% @OMA.S_mo_320771.main := by
  refine ⟨1, rows, by simp, by simp, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Matrix.one_apply_ne (ne_of_gt h)
  · decide
  · intro j i hi
    exact False.elim (by omega)
  · decide
  · intro s
    have hrow : ∃ i : Fin 3, ∀ j : Fin 3,
        rows i + s ≠ Fin.castLE (by decide) j := by
      have h : ∀ t : Fin 7, ∃ i : Fin 3, ∀ j : Fin 3,
          rows i + t ≠ Fin.castLE (by decide) j := by decide
      exact h s
    obtain ⟨i, hi⟩ := hrow
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    exact Matrix.one_apply_ne (hi j)
