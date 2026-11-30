import OMAStatements.S_mo_150441
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_150441.main := by
  classical
  intro X G _ _ _ _ _ μ p mp _ _ _
  refine ⟨Measure.dirac 0, inferInstance, ?_, ?_⟩
  · intro g
    rw [Measure.map_dirac, map_zero]
  · intro A _ _
    by_cases h : (0 : Lp ℝ p μ) ∈ A
    · exact Or.inr (by simp [Measure.dirac_apply, h])
    · exact Or.inl (by simp [Measure.dirac_apply, h])
