import OMAStatements.S_mo_244403

open OMA.S_mo_244403
open scoped BigOperators

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_244403.main := by
  intro C _ _ X _
  dsimp only
  let F := GaloisCategory.getFiberFunctor C
  have splitIso {Y : C} [IsConnected Y] (f : Y ⟶ X)
      (s : X ⟶ Y) (hs : s ≫ f = 𝟙 X) : IsIso f := by
    have : Epi s := epi_of_nonempty_of_isConnected F s
    have hs' : f ≫ s = 𝟙 Y := by
      apply (cancel_epi s).mp
      simp [← Category.assoc, hs]
    exact ⟨⟨s, hs', hs⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h A _ f
    have : Epi f := epi_of_nonempty_of_isConnected F f
    obtain ⟨s, hs⟩ := h A f
    exact splitIso f s hs
  · intro h Y _ f _
    obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F Y
    have := h A (g ≫ f)
    exact ⟨inv (g ≫ f) ≫ g, by simp [Category.assoc]⟩
  · intro h
    obtain ⟨A, f, hA⟩ := exists_hom_from_galois_of_connected F X
    have : Epi f := epi_of_nonempty_of_isConnected F f
    obtain ⟨s, hs⟩ := h A f
    let := splitIso f s hs
    let e := asIso f
    apply (isGalois_iff_pretransitive F X).mpr
    constructor
    intro x y
    obtain ⟨φ, hφ⟩ := (evaluation_aut_surjective_of_isGalois F A (F.map e.inv x))
      (F.map e.inv y)
    change F.map φ.hom (F.map e.inv x) = F.map e.inv y at hφ
    refine ⟨e.symm ≪≫ φ ≪≫ e, ?_⟩
    change F.map (e.inv ≫ φ.hom ≫ e.hom) x = y
    simp only [Functor.map_comp, FintypeCat.comp_apply]
    rw [hφ, ← FintypeCat.comp_apply, ← F.map_comp]
    simp
