import Mathlib

/-!
# intersection of left and right orthogonals of a module

Source: https://mathoverflow.net/questions/359364
Credit: @marcusbuffett
-/

namespace OMA.S_mo_359364

open scoped BigOperators

open CategoryTheory CategoryTheory.Abelian

universe w v u

def orthogonal {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (M X : C) : Prop :=
  Subsingleton (Ext M X 1) ∧ Subsingleton (Ext X M 1)

/-- The intersection of the left and right first-Ext orthogonals is closed
under extensions and direct summands, even in an arbitrary abelian category
with small Ext groups. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C] (M : C),
    (∀ S : ShortComplex C, S.ShortExact →
      orthogonal M S.X₁ → orthogonal M S.X₃ → orthogonal M S.X₂) ∧
    (∀ (X Y : C) (i : X ⟶ Y) (r : Y ⟶ X),
      i ≫ r = 𝟙 X → orthogonal M Y → orthogonal M X) := by
  sorry

end OMA.S_mo_359364
