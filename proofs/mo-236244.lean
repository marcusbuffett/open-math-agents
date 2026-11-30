import OMAStatements.S_mo_236244
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb x d
  have hx : Int.fract x ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  constructor
  · exact
      Real.hasSum_ofDigitsTerm_digits (Int.fract x) hb hx
  · intro N a
    have h₁ := Real.sum_ofDigitsTerm_digits_le (b := b) hx N
    have h₂ := Real.le_sum_ofDigitsTerm_digits (b := b) hx N
    dsimp only [Int.fract] at h₁ h₂
    dsimp only [a, d, Int.fract]
    constructor <;> linarith
