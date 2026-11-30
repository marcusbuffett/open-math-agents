import Mathlib

/-!
# Relative projectivness and tensor products

Source: https://mathoverflow.net/questions/351544
Credit: @marcusbuffett
-/

namespace OMA.S_mo_351544

open scoped BigOperators

open CategoryTheory
open scoped MonoidalCategory

universe v₁ v₂ u₁ u₂

/-- A strong monoidal restriction functor into a right rigid category supplies
the relative projectivity property without a Hopf algebra presentation. -/
theorem main : ∀
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D]
    (res : C ⥤ D) [res.Monoidal] (P X : C),
    Projective (res.obj P) → Projective (res.obj (P ⊗ X)) := by
  sorry

end OMA.S_mo_351544
