import Mathlib

/-!
# Right adjoint preserving (trivial) cofibrations between cofibrant objects

Source: https://mathoverflow.net/questions/332597
Credit: @marcusbuffett

The two-element lattice and its product category have the discrete model
structure (all maps are cofibrations and fibrations, and weak equivalences
are the isomorphisms). Meet is right adjoint to the diagonal. It
preserves cofibrations and trivial cofibrations, but has no right adjoint
of its own.
-/

namespace OMA.S_mo_332597

open CategoryTheory HomotopicalAlgebra

abbrev Square := ULift.{0} (Bool × Bool)

def diagonalFunctor : Bool ⥤ Square :=
  Monotone.functor (f := fun b => ULift.up (b, b)) (fun _ _ h => ⟨h, h⟩)

def meetFunctor : Square ⥤ Bool :=
  Monotone.functor (f := fun X => X.down.1 ⊓ X.down.2)
    (fun _ _ h => inf_le_inf h.1 h.2)

theorem main :
    ∃ (sourceModel : ModelCategory Square) (targetModel : ModelCategory Bool),
      letI := sourceModel
      letI := targetModel
      Nonempty (diagonalFunctor ⊣ meetFunctor) ∧ ¬ meetFunctor.IsLeftAdjoint ∧
      (∀ {X Y : Square} (f : X ⟶ Y), Fibration f → Fibration (meetFunctor.map f)) ∧
      (∀ {X Y : Square} (f : X ⟶ Y),
        trivialFibrations _ f → trivialFibrations _ (meetFunctor.map f)) ∧
      (∀ {X Y : Square} (f : X ⟶ Y), Cofibration f → Cofibration (meetFunctor.map f)) ∧
      (∀ {X Y : Square} (f : X ⟶ Y),
        trivialCofibrations _ f → trivialCofibrations _ (meetFunctor.map f)) := by
  sorry

end OMA.S_mo_332597
