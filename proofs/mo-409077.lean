import OMAStatements.S_mo_409077
import Mathlib

open OMA.S_mo_409077

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  refine ⟨⟨fun _ _ => True, fun _ _ => False, ?_⟩, ?_⟩
  · exact fun h => h PUnit.unit PUnit.unit trivial
  intro X Y r
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨y, z⟩ ⟨hy, heq⟩
    exact ⟨hy, heq ▸ hy⟩
  · constructor
    · intro h x
      change afterDiscard r x PUnit.unit
      rw [h]
      trivial
    · intro h
      funext x _
      exact propext ⟨fun _ => trivial, fun _ => h x⟩
  · constructor
    · intro h x y z hy hz
      have hcopy : copyAfter r x (y, z) := h.symm ▸ (show afterCopy r x (y, z) from ⟨hy, hz⟩)
      exact hcopy.2
    · intro h
      funext x pair
      apply propext
      rcases pair with ⟨y, z⟩
      constructor
      · rintro ⟨hy, heq⟩
        exact ⟨hy, heq ▸ hy⟩
      · rintro ⟨hy, hz⟩
        exact ⟨hy, h x y z hy hz⟩
