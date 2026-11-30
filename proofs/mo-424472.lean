import OMAStatements.S_mo_424472
import Mathlib

open OMA.S_mo_424472

open CategoryTheory MonoidalCategory Category
universe u v

private theorem comparisonExt {A B : Obj.{u,v}} {F G : Mixed A B}
    {a b : Comparison F G} (h : a.nat = b.nat) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem naturalLeftAssoc {A B : Obj.{u,v}} (F : Mixed A B)
    {X Y : A.carrier} (f : X ⟶ Y) (Z : A.carrier) {W : B.carrier}
    (g : F.functor.obj Y ⊗ F.functor.obj Z ⟶ W) :
    F.tensor X Z ≫ F.functor.map f ▷ F.functor.obj Z ≫ g =
      F.functor.map (f ▷ Z) ≫ F.tensor Y Z ≫ g := by
  simp only [← assoc, F.naturalLeft]

private theorem naturalRightAssoc {A B : Obj.{u,v}} (F : Mixed A B)
    (X : A.carrier) {Y Z : A.carrier} (f : Y ⟶ Z) {W : B.carrier}
    (g : F.functor.obj X ⊗ F.functor.obj Z ⟶ W) :
    F.tensor X Y ≫ F.functor.obj X ◁ F.functor.map f ≫ g =
      F.functor.map (X ◁ f) ≫ F.tensor X Z ≫ g := by
  simp only [← assoc, F.naturalRight]

private theorem leftUnitAssoc {A B : Obj.{u,v}} (F : Mixed A B) (X : A.carrier)
    {W : B.carrier} (g : F.functor.obj (𝟙_ A.carrier) ⊗ F.functor.obj X ⟶ W) :
    F.functor.map (λ_ X).inv ≫ F.tensor (𝟙_ A.carrier) X ≫ g =
      (λ_ (F.functor.obj X)).inv ≫ F.unit ▷ F.functor.obj X ≫ g := by
  simp only [← assoc, F.leftUnit]

private theorem rightUnitAssoc {A B : Obj.{u,v}} (F : Mixed A B) (X : A.carrier)
    {W : B.carrier} (g : F.functor.obj X ⊗ F.functor.obj (𝟙_ A.carrier) ⟶ W) :
    F.functor.map (ρ_ X).inv ≫ F.tensor X (𝟙_ A.carrier) ≫ g =
      (ρ_ (F.functor.obj X)).inv ≫ F.functor.obj X ◁ F.unit ≫ g := by
  simp only [← assoc, F.rightUnit]

private abbrev one (A : Obj.{u,v}) : Mixed A A where
  functor := 𝟭 _
  unit := 𝟙 _
  tensor _ _ := 𝟙 _
  naturalLeft _ _ := by simp
  naturalRight _ _ := by simp
  associativity _ _ _ := by simp
  leftUnit _ := by simp
  rightUnit _ := by simp

private abbrev times {A B C : Obj.{u,v}} (F : Mixed A B) (G : Mixed B C) : Mixed A C where
  functor := F.functor ⋙ G.functor
  unit := G.unit ≫ G.functor.map F.unit
  tensor X Y := G.functor.map (F.tensor X Y) ≫ G.tensor _ _
  naturalLeft f X' := by
    dsimp
    rw [assoc, G.naturalLeft, ← G.functor.map_comp_assoc, F.naturalLeft, G.functor.map_comp, assoc]
  naturalRight X' {_ _} f := by
    dsimp
    rw [assoc, G.naturalRight, ← G.functor.map_comp_assoc, F.naturalRight, G.functor.map_comp, assoc]
  associativity X Y Z := by
    dsimp
    rw [comp_whiskerRight, assoc, assoc, assoc, naturalLeftAssoc G, G.associativity,
      ← G.functor.map_comp_assoc, ← G.functor.map_comp_assoc, assoc, F.associativity,
      G.functor.map_comp, G.functor.map_comp, assoc, assoc, MonoidalCategory.whiskerLeft_comp,
      naturalRightAssoc G]
  leftUnit X := by
    dsimp
    rw [← G.functor.map_comp_assoc, F.leftUnit, G.functor.map_comp, assoc,
      ← G.naturalLeft, leftUnitAssoc G, comp_whiskerRight]
  rightUnit X := by
    dsimp
    rw [← G.functor.map_comp_assoc, F.rightUnit, G.functor.map_comp, assoc,
      ← G.naturalRight, rightUnitAssoc G, MonoidalCategory.whiskerLeft_comp]

private abbrev identity {A B : Obj.{u,v}} (F : Mixed A B) : Comparison F F where
  nat := 𝟙 _
  unit := by simp
  tensor _ _ := by simp

private abbrev vertical {A B : Obj.{u,v}} {F G H : Mixed A B}
    (a : Comparison F G) (b : Comparison G H) : Comparison F H where
  nat := a.nat ≫ b.nat
  unit := by dsimp; rw [← assoc, a.unit, b.unit]
  tensor X Y := by
    dsimp
    rw [← tensorHom_comp_tensorHom, ← assoc, a.tensor, assoc, b.tensor, ← assoc]

private instance homCat (A B : Obj.{u,v}) : Category (Mixed A B) where
  Hom := Comparison
  id := identity
  comp := vertical
  id_comp _ := by apply comparisonExt; ext X; simp
  comp_id _ := by apply comparisonExt; ext X; simp
  assoc _ _ _ := by apply comparisonExt; ext X; simp

@[simp]
private theorem identityApp {A B : Obj.{u,v}} (F : Mixed A B) (X : A.carrier) :
    (𝟙 F : F ⟶ F).nat.app X = 𝟙 _ := rfl

@[simp]
private theorem verticalApp {A B : Obj.{u,v}} {F G H : Mixed A B}
    (a : F ⟶ G) (b : G ⟶ H) (X : A.carrier) :
    (a ≫ b).nat.app X = a.nat.app X ≫ b.nat.app X := rfl

private abbrev leftWhisker {A B C : Obj.{u,v}} (F : Mixed A B)
    {G H : Mixed B C} (a : Comparison G H) : Comparison (times F G) (times F H) where
  nat := Functor.whiskerLeft F.functor a.nat
  unit := by
    dsimp [times]
    rw [assoc, a.nat.naturality, ← assoc, a.unit]
  tensor X Y := by
    dsimp [times]
    rw [assoc, a.tensor, ← a.nat.naturality_assoc]

private abbrev rightWhisker {A B C : Obj.{u,v}} {F G : Mixed A B}
    (a : Comparison F G) (H : Mixed B C) : Comparison (times F H) (times G H) where
  nat := Functor.whiskerRight a.nat H.functor
  unit := by
    dsimp [times]
    rw [assoc, ← H.functor.map_comp, a.unit]
  tensor X Y := by
    dsimp [times]
    have hn {V W X Y : B.carrier} (f : V ⟶ W) (g : X ⟶ Y) :
        H.tensor V X ≫ (H.functor.map f ⊗ₘ H.functor.map g) =
          H.functor.map (f ⊗ₘ g) ≫ H.tensor W Y := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, naturalLeftAssoc H, H.naturalRight,
        ← H.functor.map_comp_assoc]
    rw [assoc, hn, ← H.functor.map_comp_assoc, a.tensor, H.functor.map_comp, assoc]

private abbrev oneLeft {A B : Obj.{u,v}} (F : Mixed A B) : times (one A) F ≅ F where
  hom := ⟨(Functor.leftUnitor F.functor).hom, by simp [times, one], fun _ _ => by simp [times, one]⟩
  inv := ⟨(Functor.leftUnitor F.functor).inv, by simp [times, one], fun _ _ => by simp [times, one]⟩
  hom_inv_id := by apply comparisonExt; ext X; simp
  inv_hom_id := by apply comparisonExt; ext X; simp

private abbrev oneRight {A B : Obj.{u,v}} (F : Mixed A B) : times F (one B) ≅ F where
  hom := ⟨(Functor.rightUnitor F.functor).hom, by simp [times, one], fun _ _ => by simp [times, one]⟩
  inv := ⟨(Functor.rightUnitor F.functor).inv, by simp [times, one], fun _ _ => by simp [times, one]⟩
  hom_inv_id := by apply comparisonExt; ext X; simp
  inv_hom_id := by apply comparisonExt; ext X; simp

private abbrev mixedAssociator {A B C D : Obj.{u,v}} (F : Mixed A B) (G : Mixed B C) (H : Mixed C D) :
    times (times F G) H ≅ times F (times G H) where
  hom := ⟨(Functor.associator F.functor G.functor H.functor).hom,
    by simp [times], fun _ _ => by simp [times]⟩
  inv := ⟨(Functor.associator F.functor G.functor H.functor).inv,
    by simp [times], fun _ _ => by simp [times]⟩
  hom_inv_id := by apply comparisonExt; ext X; simp
  inv_hom_id := by apply comparisonExt; ext X; simp

private abbrev mixedBicategory : Bicategory.{max u v, max u v, max u v + 1} Obj.{u,v} where
  Hom := Mixed
  id := one
  comp := times
  homCategory := homCat
  whiskerLeft := leftWhisker
  whiskerRight := rightWhisker
  associator := mixedAssociator
  leftUnitor := oneLeft
  rightUnitor := oneRight
  whiskerLeft_id := by intros; apply comparisonExt; ext X; simp [leftWhisker]
  whiskerLeft_comp := by intros; apply comparisonExt; ext X; simp [leftWhisker]
  id_whiskerLeft := by intros; apply comparisonExt; ext X; simp [oneLeft, one, leftWhisker]
  comp_whiskerLeft := by intros; apply comparisonExt; ext X; simp [mixedAssociator, times, leftWhisker]
  id_whiskerRight := by intros; apply comparisonExt; ext X; simp [rightWhisker]
  comp_whiskerRight := by intros; apply comparisonExt; ext X; simp [rightWhisker]
  whiskerRight_id := by intros; apply comparisonExt; ext X; simp [oneRight, one, rightWhisker]
  whiskerRight_comp := by intros; apply comparisonExt; ext X; simp [mixedAssociator, times, rightWhisker]
  whisker_assoc := by intros; apply comparisonExt; ext X; simp [mixedAssociator, leftWhisker, rightWhisker]
  whisker_exchange := by
    intro a b c f g h i μ ν
    apply comparisonExt
    ext X
    simpa [leftWhisker, rightWhisker] using (ν.nat.naturality (μ.nat.app X)).symm
  pentagon := by intros; apply comparisonExt; ext X; simp [mixedAssociator, times, leftWhisker, rightWhisker]
  triangle := by intros; apply comparisonExt; ext X; simp [mixedAssociator, oneLeft, oneRight, times, leftWhisker, rightWhisker]

theorem OMA.solution : type_of% @OMA.S_mo_424472.main := by
  exact ⟨mixedBicategory, rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
