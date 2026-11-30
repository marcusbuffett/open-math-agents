import OMAStatements.S_mo_426532
import Mathlib

open CategoryTheory Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C _ D _ J _ _ L R a I X hdet hcompact
  let probe (i : I) := coyoneda.obj (op (X i))
  let target (i : I) := coyoneda.obj (op (L.obj (X i)))
  let e (i : I) : target i ≅ R ⋙ probe i :=
    NatIso.ofComponents (fun Y => (a.homEquiv (X i) Y).toIso)
      (fun {Y W} f => by
        ext g
        exact a.homEquiv_naturality_right g f)
  let _ : ∀ i, PreservesColimitsOfShape J (probe i) := hcompact
  constructor
  · intro h i
    let _ : PreservesColimitsOfShape J R := h
    exact preservesColimitsOfShape_of_natIso (e i).symm
  · intro h
    have aux (i : I) : PreservesColimitsOfShape J (R ⋙ probe i) := by
      let _ : PreservesColimitsOfShape J (target i) := h i
      exact preservesColimitsOfShape_of_natIso (e i)
    refine ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩
    refine ⟨hdet.jointlyReflectsColimit (fun i => ?_)⟩
    let _ : PreservesColimitsOfShape J (R ⋙ probe i) := aux i
    exact isColimitOfPreserves (R ⋙ probe i) hc
