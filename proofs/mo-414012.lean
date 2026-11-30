import OMAStatements.S_mo_414012
import Mathlib

open OMA.S_mo_414012

open CategoryTheory

private def edge : false ⟶ true := homOfLE (by decide)

private def endpoint {D : Type*} [Category* D] (A : Arrow D) : Bool → D
  | false => A.left
  | true => A.right

private def diagramMap {D : Type*} [Category* D] (A : Arrow D)
    {a b : Bool} (f : a ⟶ b) : endpoint A a ⟶ endpoint A b := by
  cases a <;> cases b
  · exact 𝟙 _
  · exact A.hom
  · exact ((by decide : ¬ true ≤ false) (leOfHom f)).elim
  · exact 𝟙 _

private def diagram {D : Type*} [Category* D] (A : Arrow D) : Bool ⥤ D where
  obj := endpoint A
  map := diagramMap A
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    all_goals first
      | exact ((by decide : ¬ true ≤ false) (leOfHom f)).elim
      | exact ((by decide : ¬ true ≤ false) (leOfHom g)).elim
      | simp [diagramMap, endpoint, Category.comp_id, Category.id_comp]

private def arrowDiagram {D : Type*} [Category* D] : Arrow D ⥤ Bool ⥤ D where
  obj := diagram
  map {A B} s :=
    { app := fun a => Bool.rec (motive := fun a => endpoint A a ⟶ endpoint B a)
        s.left s.right a
      naturality := by
        intro a b f
        cases a <;> cases b
        · simp [diagram, diagramMap, endpoint, Category.comp_id, Category.id_comp]
        · exact s.w.symm
        · exact ((by decide : ¬ true ≤ false) (leOfHom f)).elim
        · simp [diagram, diagramMap, endpoint, Category.comp_id, Category.id_comp] }
  map_id _ := by ext a; cases a <;> rfl
  map_comp _ _ := by ext a; cases a <;> rfl

private def diagramArrow {D : Type*} [Category* D] : (Bool ⥤ D) ⥤ Arrow D where
  obj F := Arrow.mk (F.map edge)
  map f := Arrow.homMk (f.app false) (f.app true) (f.naturality edge).symm
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

private def arrowEquiv {D : Type*} [Category* D] : Arrow D ≌ (Bool ⥤ D) where
  functor := arrowDiagram
  inverse := diagramArrow
  unitIso := NatIso.ofComponents (fun A => Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    change 𝟙 _ ≫ A.hom = A.hom ≫ 𝟙 _
    simp)) (by
    intro A B s
    apply Arrow.hom_ext
    · change s.left ≫ 𝟙 B.left = 𝟙 A.left ≫ s.left
      simp
    · change s.right ≫ 𝟙 B.right = 𝟙 A.right ≫ s.right
      simp)
  counitIso := NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun a => by cases a <;> exact Iso.refl _)
      (by
        intro a b f
        cases a <;> cases b
        · simp [diagramArrow, arrowDiagram, diagram, diagramMap, endpoint, Category.comp_id, Category.id_comp,
            show f = 𝟙 false from Subsingleton.elim _ _]
        · simp [diagramArrow, arrowDiagram, diagram, diagramMap, endpoint, Category.comp_id, Category.id_comp,
            show f = edge from Subsingleton.elim _ _]
        · exact ((by decide : ¬ true ≤ false) (leOfHom f)).elim
        · simp [diagramArrow, arrowDiagram, diagram, diagramMap, endpoint, Category.comp_id, Category.id_comp,
            show f = 𝟙 true from Subsingleton.elim _ _]))
    (by
      intro F G f
      ext a
      cases a
      · change f.app false ≫ 𝟙 (G.obj false) = 𝟙 (F.obj false) ≫ f.app false
        simp
      · change f.app true ≫ 𝟙 (G.obj true) = 𝟙 (F.obj true) ≫ f.app true
        simp)
  functor_unitIso_comp A := by
    ext a
    cases a
    · change 𝟙 A.left ≫ 𝟙 A.left = 𝟙 A.left
      simp
    · change 𝟙 A.right ≫ 𝟙 A.right = 𝟙 A.right
      simp

theorem OMA.solution : type_of% @OMA.S_mo_414012.main := by
  intro C _
  exact ⟨arrowEquiv.trans Functor.currying⟩
