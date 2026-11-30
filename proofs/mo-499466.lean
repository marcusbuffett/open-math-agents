import OMAStatements.S_mo_499466
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_499466

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨rfl, rfl, ?_⟩
  intro G
  constructor
  · rintro ⟨F, rfl⟩ v
    let D := opOp WalkingReflexivePair ⋙ F
    exact ⟨congrArg (fun f : D.obj .zero ⟶ D.obj .zero ↦ f v)
        (WalkingReflexivePair.map_reflexion_comp_map_left D),
      congrArg (fun f : D.obj .zero ⟶ D.obj .zero ↦ f v)
        (WalkingReflexivePair.map_reflexion_comp_map_right D)⟩
  · intro h
    have hs : TypeCat.ofHom G.loop ≫ TypeCat.ofHom G.source = 𝟙 G.vertices := by
      ext v
      exact (h v).1
    have ht : TypeCat.ofHom G.loop ≫ TypeCat.ofHom G.target = 𝟙 G.vertices := by
      ext v
      exact (h v).2
    exact ⟨unopUnop WalkingReflexivePair ⋙
      reflexivePair (TypeCat.ofHom G.source)
        (TypeCat.ofHom G.target) (TypeCat.ofHom G.loop) hs ht, rfl⟩
