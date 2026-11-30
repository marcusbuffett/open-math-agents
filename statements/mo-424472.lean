import Mathlib

/-!
# Has anyone heard of a Lax Monoidal Functor where one of the arrows is flipped?

Source: https://mathoverflow.net/questions/424472
Credit: @marcusbuffett

The functors described in the question admit a bicategory structure. A
2-cell is a natural transformation preserving the unit comparison and
the tensor comparison. The right unit square uses the tensor of the
identity of the object with the unit comparison.
-/

namespace OMA.S_mo_424472

open CategoryTheory MonoidalCategory
universe u v

structure Obj where
  carrier : Type u
  [cat : Category.{v} carrier]
  [mon : MonoidalCategory carrier]

instance (A : Obj.{u,v}) : Category.{v} A.carrier := A.cat
instance (A : Obj.{u,v}) : MonoidalCategory A.carrier := A.mon

structure Mixed (A B : Obj.{u,v}) where
  functor : A.carrier ⥤ B.carrier
  unit : 𝟙_ B.carrier ⟶ functor.obj (𝟙_ A.carrier)
  tensor (X Y : A.carrier) : functor.obj (X ⊗ Y) ⟶ functor.obj X ⊗ functor.obj Y
  naturalLeft {X Y : A.carrier} (f : X ⟶ Y) (Z : A.carrier) :
    tensor X Z ≫ functor.map f ▷ functor.obj Z = functor.map (f ▷ Z) ≫ tensor Y Z
  naturalRight (X : A.carrier) {Y Z : A.carrier} (f : Y ⟶ Z) :
    tensor X Y ≫ functor.obj X ◁ functor.map f = functor.map (X ◁ f) ≫ tensor X Z
  associativity (X Y Z : A.carrier) :
    tensor (X ⊗ Y) Z ≫ tensor X Y ▷ functor.obj Z ≫
      (α_ (functor.obj X) (functor.obj Y) (functor.obj Z)).hom =
    functor.map (α_ X Y Z).hom ≫ tensor X (Y ⊗ Z) ≫ functor.obj X ◁ tensor Y Z
  leftUnit (X : A.carrier) :
    functor.map (λ_ X).inv ≫ tensor (𝟙_ A.carrier) X = (λ_ (functor.obj X)).inv ≫ unit ▷ functor.obj X
  rightUnit (X : A.carrier) :
    functor.map (ρ_ X).inv ≫ tensor X (𝟙_ A.carrier) = (ρ_ (functor.obj X)).inv ≫ functor.obj X ◁ unit

structure Comparison {A B : Obj.{u,v}} (F G : Mixed A B) where
  nat : F.functor ⟶ G.functor
  unit : F.unit ≫ nat.app (𝟙_ A.carrier) = G.unit
  tensor (X Y : A.carrier) : F.tensor X Y ≫ (nat.app X ⊗ₘ nat.app Y) =
    nat.app (X ⊗ Y) ≫ G.tensor X Y

def DescribedBicategory : Prop :=
  ∃ bicat : Bicategory.{max u v, max u v, max u v + 1} Obj.{u,v},
    ∃ h : bicat.Hom = Mixed,
      let asMixed (A B : Obj.{u,v}) (F : bicat.Hom A B) : Mixed A B :=
        (congrFun (congrFun h A) B) ▸ F
      (∀ A B (F G : Mixed A B),
        @Quiver.Hom _ (bicat.homCategory A B).toQuiver
          ((congrFun (congrFun h A) B).symm ▸ F)
          ((congrFun (congrFun h A) B).symm ▸ G) = Comparison F G) ∧
      (∀ A, (asMixed A A (bicat.id A)).functor = 𝟭 A.carrier) ∧
      (∀ A B C (F : bicat.Hom A B) (G : bicat.Hom B C),
        (asMixed A C (bicat.comp F G)).functor =
          (asMixed A B F).functor ⋙ (asMixed B C G).functor)

theorem main :
  DescribedBicategory.{u,v} := by
  sorry

end OMA.S_mo_424472
