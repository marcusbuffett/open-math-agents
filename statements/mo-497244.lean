import Mathlib

/-!
# Limits over Fibered Categories

Source: https://mathoverflow.net/questions/497244
Credit: @marcusbuffett
-/

namespace OMA.S_mo_497244

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

universe u v w u' v' w'

/-- The inclusion of the fiber over `i` into the category of arrows out of
`i` with codomain in the image of the fibration. -/
def fiberArrows {J : Type u} {I : Type v} [Category.{u'} J] [Category.{v'} I]
    (p : J ⥤ I) (i : I) : p.Fiber i ⥤ StructuredArrow i p where
  obj x := StructuredArrow.mk (eqToHom x.property.symm)
  map f := StructuredArrow.homMk f.val (by
    have : p.IsHomLift (𝟙 i) f.val := f.property
    rw [IsHomLift.fac' p (𝟙 i) f.val]
    simp)

/-- The fiberwise limiting cones assemble into the pointwise right Kan
extension along the fibration. Taking its limit over the base gives
the limit of the original diagram on the total category. -/
theorem main :
    ∀ (J : Type u) (I : Type v) (C : Type w)
      [Category.{u'} J] [Category.{v'} I] [Category.{w'} C]
      (p : J ⥤ I) [p.IsFibered] (F : J ⥤ C) [HasLimitsOfShape I C],
      (∀ i : I, HasLimit (Functor.Fiber.fiberInclusion (p := p) (S := i) ⋙ F)) →
      ∃ E : Functor.RightExtension p F,
        (∀ i : I, Nonempty (IsLimit ((E.coneAt i).whisker (fiberArrows p i)))) ∧
        ∃ c : Cone F, Nonempty (IsLimit c) ∧ Nonempty (c.pt ≅ limit E.left) := by
  sorry

end OMA.S_mo_497244
