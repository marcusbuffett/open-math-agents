import Mathlib

/-!
# When is a Grothendieck construction a presheaf category?

Source: https://mathoverflow.net/questions/414012
Credit: @marcusbuffett

There is a presheaf category as total category when the fibers over
presheaves X are the slice categories over X and the transition functors
are pullbacks. An object of the Grothendieck construction is a map into X.
A morphism is a commutative square, by the universal property of pullback.
Thus the total category is the arrow category of the presheaf category.
Using the two-element ordered category as the walking arrow, that
arrow category is itself a presheaf category on a product with the
opposite of the walking arrow.
-/

namespace OMA.S_mo_414012

open CategoryTheory

theorem main :
    ∀ (C : Type) [SmallCategory C],
      Nonempty (Arrow (Cᵒᵖ ⥤ Type) ≌ (Bool × Cᵒᵖ ⥤ Type)) := by
  sorry

end OMA.S_mo_414012
