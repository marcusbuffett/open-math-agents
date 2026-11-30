import OMAStatements.S_mo_297639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r
  dsimp only
  intro hsemigroup
  have hzero :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => Complex.exp ((0 : ℝ) * z) • R z) center r =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r := by simp
  refine ⟨hzero, ?_, ?_, ?_⟩
  · intro t ht x
    refine ⟨((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => Complex.exp ((t : ℂ) * z) • R z) center r) x, ?_⟩
    rw [← hzero, ← ContinuousLinearMap.comp_apply, ← hsemigroup 0 t (le_refl 0) ht, zero_add]
  · rintro x ⟨y, rfl⟩
    rw [← hzero, ← ContinuousLinearMap.comp_apply,
      ← hsemigroup 0 0 (le_refl 0) (le_refl 0), zero_add]
  · constructor
    · intro hid x
      exact ⟨x, by rw [← hzero, hid]; rfl⟩
    · intro hsurj
      ext x
      obtain ⟨y, rfl⟩ := hsurj x
      rw [ContinuousLinearMap.id_apply, ← hzero, ← ContinuousLinearMap.comp_apply,
        ← hsemigroup 0 0 (le_refl 0) (le_refl 0), zero_add]
