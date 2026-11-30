import OMAStatements.S_mo_471372
import Mathlib

open OMA.S_mo_471372

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

private theorem relation_natural {C : Type} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℂ C] {X Y : C} (f : X ⟶ Y) :
    alternatingRelation X ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ alternatingRelation Y := by
  simp only [alternatingRelation, Preadditive.sub_comp, Preadditive.comp_sub,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rw [BraidedCategory.braiding_naturality]

theorem OMA.solution : type_of% @OMA.S_mo_471372.main := by
  intro C _ _ _ _ _ _
  let W : C ⥤ C :=
    { obj X := cokernel (alternatingRelation X)
      map := fun {X Y} f =>
        cokernel.desc (alternatingRelation X) ((f ⊗ₘ f) ≫ cokernel.π (alternatingRelation Y)) (by
          rw [← Category.assoc, relation_natural, Category.assoc, cokernel.condition, comp_zero])
      map_id := by
        intro X
        rw [← cancel_epi (cokernel.π (alternatingRelation X))]
        simp
      map_comp := by
        intro X Y Z f g
        rw [← cancel_epi (cokernel.π (alternatingRelation X))]
        simp [Category.assoc] }
  let π : squareFunctor C ⟶ W :=
    { app X := cokernel.π (alternatingRelation X)
      naturality := by intro X Y f; simp [W, squareFunctor] }
  exact ⟨W, π, fun X => cokernel.condition _, fun X => ⟨cokernelIsCokernel (alternatingRelation X)⟩⟩
