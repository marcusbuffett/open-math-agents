import OMAStatements.S_mo_158484

open OMA.S_mo_158484
open scoped BigOperators

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  let P := (Functor.const PointSiteᵒᵖ).obj (ℕ : Type)
  let F := (constantSheaf pointTopology (Type)).obj (ℕ : Type)
  refine ⟨F, ⟨⟨ℕ, ⟨Iso.refl _⟩⟩⟩, ?_⟩
  let h := isoSheafify pointTopology (Presheaf.isSheaf_bot P)
  let e := (GrothendieckTopology.pointBotPresheafFiberIso
    (A := Type) pointObject).app F.obj
  let i := h.app (op pointObject) ≪≫ e.symm
  intro hf
  change Finite ((GrothendieckTopology.pointBot pointObject).presheafFiber.obj F.obj) at hf
  letI := hf
  haveI : Finite ℕ := Finite.of_injective i.toEquiv i.toEquiv.injective
  exact not_finite ℕ
