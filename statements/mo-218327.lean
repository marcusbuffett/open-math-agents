import Mathlib

/-!
# On a very weak notion of fibration (of topological spaces)

Source: https://mathoverflow.net/questions/218327
Credit: @marcusbuffett

Here is a sufficient condition for the ordinary fiber to compute the
homotopy fiber at a single point. The base may be any real normed vector
space, and the chosen ordinary fiber must be a deformation retract of the
total space. The canonical map from the ordinary fiber to the homotopy
fiber, sending a point to its constant path, is then a homotopy equivalence.
-/

namespace OMA.S_mo_218327

open scoped unitInterval

def fiber {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (x : X) := {y : Y // f y = x}

instance {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (x : X) : TopologicalSpace (fiber f x) :=
  inferInstanceAs (TopologicalSpace {y : Y // f y = x})

def homotopyFiber {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (x : X) :=
  {p : Y × C(I, X) // p.2 0 = f p.1 ∧ p.2 1 = x}

instance {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (x : X) : TopologicalSpace (homotopyFiber f x) :=
  inferInstanceAs (TopologicalSpace {p : Y × C(I, X) // p.2 0 = f p.1 ∧ p.2 1 = x})

theorem main :
    ∀ {Y X : Type} [TopologicalSpace Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
      (f : C(Y, X)) (x : X) (r : C(Y, fiber f x)),
      (∀ y : fiber f x, r y.val = y) →
      (∃ h : C(I × Y, Y), (∀ y, h (0, y) = (r y).val) ∧ (∀ y, h (1, y) = y)) →
      ∃ e : ContinuousMap.HomotopyEquiv (fiber f x) (homotopyFiber f x),
        ∀ y : fiber f x, e y = ⟨(y.val, ContinuousMap.const I x), ⟨y.property.symm, rfl⟩⟩ := by
  sorry

end OMA.S_mo_218327
