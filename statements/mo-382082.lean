import Mathlib

/-!
# Derived category of an abelian monoidal category

Source: https://mathoverflow.net/questions/382082
Credit: @marcusbuffett

A bilinear tensor on an abelian category need not extend the original
tensor to a triangulated tensor on its derived category with the inclusion
in degree zero strong monoidal. For abelian groups, tensoring with
Z/2 is the obstruction. It kills multiplication by 2 on the tensor
unit, although that multiplication is a monomorphism. An exact
triangulated extension agreeing in degree zero would preserve that
monomorphism on degree-zero homology.
-/

namespace OMA.S_mo_382082

open CategoryTheory CategoryTheory.MonoidalCategory

abbrev Modules := ModuleCat.{0} ℤ
noncomputable instance : HasDerivedCategory.{1} Modules := HasDerivedCategory.standard _

noncomputable def torsionTensor : Modules ⥤ Modules :=
  (tensoringLeft Modules).obj (ModuleCat.of ℤ (ZMod 2))

theorem main :
    ¬ ∃ (F : DerivedCategory Modules ⥤ DerivedCategory Modules)
        (_ : F.CommShift ℤ) (_ : F.IsTriangulated),
      Nonempty (DerivedCategory.singleFunctor Modules 0 ⋙ F ≅
        torsionTensor ⋙ DerivedCategory.singleFunctor Modules 0) := by
  sorry

end OMA.S_mo_382082
