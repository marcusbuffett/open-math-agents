import Mathlib

/-!
# Day convolution on the category of copresheaves on the opposite of a monoidal closed category

Source: https://mathoverflow.net/questions/245392
Credit: @marcusbuffett

A coclosed monoidal structure would make left tensoring by each object
a right adjoint. The covariant presheaf category on the terminal
symmetric monoidal closed and coclosed category is the category of
sets. In that example there is no coclosed monoidal structure at all,
so no variant of Day convolution can give the proposed structure in
general.
-/

namespace OMA.S_mo_245392

open CategoryTheory MonoidalCategory

theorem main :
  ∀ (monoidal : MonoidalCategory (Type)),
    ¬ (∀ X : Type, ∃ L : Type ⥤ Type, Nonempty (L ⊣ tensorLeft X)) := by
  sorry

end OMA.S_mo_245392
