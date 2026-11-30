import OMAStatements.S_mo_452244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  have chars (f : G →* H) (g : G) :
      Representation.character (ρ.comp f : Representation ℂ G V) g = ρ.character (f g) := rfl
  constructor
  · refine ⟨ρ.comp r, chars r, ?_⟩
    intro hret h
    rw [chars r, hret]
  · refine ⟨Representation.tprod (ρ.comp r) (Representation.dual (ρ.comp t)), ?_⟩
    intro g
    rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual, chars r, chars t,
      map_inv]
