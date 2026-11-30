import OMAStatements.S_mo_282714

open OMA.S_mo_282714

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_282714.main := by
  intro C _ _ B _ _ hleft hright
  let μ : B ⊗ B ⟶ B := MonObj.mul
  let η : 𝟙_ C ⟶ B := MonObj.one
  let δ : B ⟶ B ⊗ B := ComonObj.comul
  let ε : B ⟶ 𝟙_ C := ComonObj.counit
  letI : ExactPairing B B :=
    { coevaluation' := η ≫ δ
      evaluation' := μ ≫ ε
      coevaluation_evaluation' := by
        calc
          _ = B ◁ η ≫ (B ◁ δ ≫ (α_ B B B).inv ≫ μ ▷ B) ≫ ε ▷ B := by
            simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          _ = _ := by rw [hleft]; simp [η, ε]
      evaluation_coevaluation' := by
        calc
          _ = η ▷ B ≫ (δ ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ) ≫ B ◁ ε := by
            simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          _ = _ := by rw [hright]; simp [η, ε] }
  have : PreservesLimits (tensorRight B) := (tensorRightAdjunction B B).rightAdjoint_preservesLimits
  exact ⟨inferInstance, inferInstance⟩
