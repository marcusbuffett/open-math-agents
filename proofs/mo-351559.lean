import OMAStatements.S_mo_351559

open OMA.S_mo_351559
open scoped BigOperators

open CategoryTheory MonoidalCategory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_351559.main := by
  intro C _ _ _
  let F := (skeletonEquivalence C).functor
  let b : BraidedCategory (Skeleton C) := BraidedCategory.ofFullyFaithful F
  let hF : F.Braided :=
    { braided := by
        intro X Y
        change LaxMonoidal.μ F X Y ≫
            F.map (F.preimageIso ((Monoidal.μIso F X Y).symm ≪≫
              β_ (F.obj X) (F.obj Y) ≪≫ Monoidal.μIso F Y X)).hom =
          (β_ (F.obj X) (F.obj Y)).hom ≫ LaxMonoidal.μ F Y X
        simp }
  let S : SymmetricCategory (Skeleton C) := SymmetricCategory.ofFaithful F
  refine ⟨S, ⟨hF⟩, (skeleton_isSkeleton _).skel, ?_, rfl⟩
  intro X Y
  exact Skeleton.toSkeleton_tensorObj X Y
