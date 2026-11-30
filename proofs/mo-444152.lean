import OMAStatements.S_mo_444152
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_444152.main := by
  intro J _ C _ F
  constructor
  · have apexInitial (c : Cone F) (hc : IsInitial c.pt) : IsInitial c :=
      IsInitial.ofUniqueHom
        (fun d => ⟨hc.to d.pt, fun j => hc.hom_ext _ _⟩)
        (fun _ f => by ext; exact hc.hom_ext _ _)
    intro Z hZ
    let z : Cone F :=
      ⟨Z, ⟨fun j => hZ.to (F.obj j), fun _ _ _ => hZ.hom_ext _ _⟩⟩
    have hz := apexInitial z hZ
    refine ⟨⟨z, rfl, ⟨hz⟩⟩, fun c => ⟨?_, fun ⟨hc⟩ => ⟨apexInitial c hc⟩⟩⟩
    rintro ⟨hc⟩
    exact ⟨hZ.ofIso ((Cone.forget F).mapIso (hz.uniqueUpToIso hc))⟩
  · have apexTerminal (c : Cocone F) (hc : IsTerminal c.pt) : IsTerminal c :=
      IsTerminal.ofUniqueHom
        (fun d => ⟨hc.from d.pt, fun j => hc.hom_ext _ _⟩)
        (fun _ f => by ext; exact hc.hom_ext _ _)
    intro Z hZ
    let z : Cocone F :=
      ⟨Z, ⟨fun j => hZ.from (F.obj j), fun _ _ _ => hZ.hom_ext _ _⟩⟩
    have hz := apexTerminal z hZ
    refine ⟨⟨z, rfl, ⟨hz⟩⟩, fun c => ⟨?_, fun ⟨hc⟩ => ⟨apexTerminal c hc⟩⟩⟩
    rintro ⟨hc⟩
    exact ⟨hZ.ofIso ((Cocone.forget F).mapIso (hz.uniqueUpToIso hc))⟩
