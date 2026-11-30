import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Is this Frobenius Monad left exact? Does it preserve equalizers?

Source: https://mathoverflow.net/questions/282714
Credit: @marcusbuffett
-/

namespace OMA.S_mo_282714


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

/-- The underlying functor of Example 5.2 preserves finite limits,
including equalizers. This holds for any Frobenius object in a monoidal
category, so it applies in particular to the Hilbert space tensor product.
A dagger Frobenius monoid has comultiplication and counit given by the
daggers of multiplication and unit. -/
theorem main :
    ∀ (C : Type*) [Category C] [MonoidalCategory C] (B : C)
      [MonObj B] [ComonObj B],
      (B ◁ ComonObj.comul ≫ (α_ B B B).inv ≫ MonObj.mul ▷ B =
        MonObj.mul ≫ ComonObj.comul) →
      (ComonObj.comul ▷ B ≫ (α_ B B B).hom ≫ B ◁ MonObj.mul =
        MonObj.mul ≫ ComonObj.comul) →
      PreservesFiniteLimits (tensorRight B) ∧
        PreservesLimitsOfShape WalkingParallelPair (tensorRight B) := by
  sorry

end OMA.S_mo_282714
