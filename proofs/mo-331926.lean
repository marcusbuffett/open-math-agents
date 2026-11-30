import OMAStatements.S_mo_331926
import Mathlib

open MeasureTheory Set OMA.S_mo_331926
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_331926.main := by
  intro n hn ⟨V, hV⟩
  have hzero : GlobalBV (fun _ : Space n ↦ 0) := by
    refine ⟨integrable_zero _ _ _, 0, ?_⟩
    intro φ _ _ _
    simp
  have hVzero := (hV (fun _ ↦ 0) measurable_const).mp hzero
  have heq : modulus (fun _ : Space n ↦ 0) = modulus (fun _ ↦ 1) := by
    funext x ε
    simp [modulus]
  have hone := ((hV (fun _ ↦ 1) measurable_const).mpr (heq ▸ hVzero)).1
  have hinf : volume (univ : Set (Space n)) = ∞ := by
    rw [volume_pi, Measure.pi_univ]
    simp [Nat.ne_of_gt hn]
  rw [integrable_const_iff_isFiniteMeasure one_ne_zero, isFiniteMeasure_iff, hinf] at hone
  exact (lt_irrefl _) hone
