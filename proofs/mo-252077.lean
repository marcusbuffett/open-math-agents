import OMAStatements.S_mo_252077
import Mathlib

open OMA.S_mo_252077

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  intro H _ _ _ e
  refine ⟨fun z => z ^ 2 • e 0, fun z => z • e 0, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨0, by simp⟩
    · refine ⟨z⁻¹, fun i => ?_⟩
      simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
  · rintro ⟨a, ha, heq⟩
    have h (z : ℝ) (hz : z ≠ 0) : a z * z = 1 := by
      have hz' := heq z 0
      simp [map_smul, e.repr_self] at hz'
      apply mul_right_cancel₀ hz
      calc
        a z * z * z = a z * z ^ 2 := by ring
        _ = z := hz'
        _ = 1 * z := by ring
    have hclosed : IsClosed {z : ℝ | a z * z = 1} :=
      isClosed_eq (ha.mul continuous_id) continuous_const
    have hz : (0 : ℝ) ∈ closure {z : ℝ | z ≠ 0} := by
      change (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ
      rw [closure_compl_singleton]
      exact Set.mem_univ _
    have hz' := closure_minimal h hclosed hz
    change a 0 * 0 = 1 at hz'
    simp at hz'
