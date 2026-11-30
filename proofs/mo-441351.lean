import OMAStatements.S_mo_441351
import Mathlib

open MeasureTheory Set OMA.S_mo_441351
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨Neg.neg, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  let B : Set ℝ := Icc 0 1
  obtain ⟨hm, he⟩ := hK B measurableSet_Icc
  have hobs : observation Neg.neg 0 = fun _ ↦ 0 := by
    funext x
    simp [observation]
  rw [hobs, lintegral_map hm measurable_const, lintegral_const, Real.volume_univ] at he
  have hv : volume B = 1 := by
    simp [B, Real.volume_Icc]
  rw [hv] at he
  by_cases hz : K 0 B = 0
  · simp [hz] at he
  · simp [ENNReal.mul_top hz] at he
