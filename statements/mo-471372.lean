import Mathlib

/-!
# Is there an alternating power functor on braided monoidal categories?

Source: https://mathoverflow.net/questions/471372
Credit: @marcusbuffett

The proposed second alternating power is functorial in a braided
complex-linear category whenever the stated cokernels exist. The
projections from the tensor squares form a natural transformation
and are the cokernels of the specified maps. No involutivity of the
braiding is required for this construction.
-/

namespace OMA.S_mo_471372

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

def squareFunctor (C : Type) [Category C] [MonoidalCategory C] : C ⥤ C where
  obj X := X ⊗ X
  map f := f ⊗ₘ f
  map_id _ := by simp
  map_comp f g := by simp

noncomputable def alternatingRelation {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear ℂ C] (X : C) : X ⊗ X ⟶ X ⊗ X :=
  𝟙 _ - (1 / 2 : ℂ) • (𝟙 _ - (β_ X X).hom)

theorem main :
  ∀ (C : Type) [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear ℂ C] [∀ X : C, HasCokernel (alternatingRelation X)],
    ∃ (W : C ⥤ C) (π : squareFunctor C ⟶ W)
      (h : ∀ X, alternatingRelation X ≫ π.app X = 0),
      ∀ X, Nonempty (IsColimit (CokernelCofork.ofπ (π.app X) (h X))) := by
  sorry

end OMA.S_mo_471372
