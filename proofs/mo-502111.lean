import OMAStatements.S_mo_502111

open OMA.S_mo_502111
open scoped BigOperators

open CategoryTheory

private def indiscrete : Type ⥤ TopCat.{0} where
  obj X := @TopCat.of X ⊤
  map {X Y} f := by
    letI : TopologicalSpace X := ⊤
    letI : TopologicalSpace Y := ⊤
    exact TopCat.ofHom ⟨fun x => f x, continuous_top⟩

private def forgetIndiscrete : (forget TopCat) ⊣ indiscrete :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => by
            letI : TopologicalSpace Y := ⊤
            exact TopCat.ofHom (X := X) (Y := Y) ⟨fun x => f x, continuous_top⟩
          invFun := fun f => ↾f
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  constructor
  · intro C D _ _ L R a _ _
    constructor
    · intro h X
      exact ⟨L.obj X, a.unit.app X, inferInstance⟩
    · intro h
      have hu (X : C) : Mono (a.unit.app X) := by
        obtain ⟨Y, f, hf⟩ := h X
        have he : a.unit.app X ≫ R.map ((a.homEquiv X Y).symm f) = f := by
          exact (a.homEquiv_apply X Y _).symm.trans ((a.homEquiv X Y).apply_symm_apply f)
        exact mono_of_mono_fac he
      exact a.faithful_L_of_mono_unit_app
  · refine ⟨indiscrete, ⟨forgetIndiscrete⟩, inferInstance, ?_, ?_, ?_⟩
    · constructor
      intro X Y f
      exact ⟨↾f, by apply TopCat.ext; intro x; rfl⟩
    · constructor
      intro X Y f g h
      apply ConcreteCategory.hom_ext _ _
      intro x
      exact ConcreteCategory.congr_hom h x
    · intro h
      let : TopologicalSpace Bool := ⊤
      let : TopologicalSpace (ULift.{0} Bool) := ⊥
      let A := TopCat.of Bool
      let B := TopCat.of (ULift.{0} Bool)
      let f : (forget TopCat).obj A ⟶ (forget TopCat).obj B := ↾ULift.up
      obtain ⟨g, hg⟩ := h.map_surjective f
      have he : (g : Bool → ULift.{0} Bool) = ULift.up :=
        funext (ConcreteCategory.congr_hom hg)
      have hb : IsOpen ({ULift.up true} : Set (ULift.{0} Bool)) := trivial
      have hs : IsOpen ((g : Bool → ULift.{0} Bool) ⁻¹' {ULift.up true}) :=
        hb.preimage g.hom.continuous_toFun
      rw [he] at hs
      have hp : ULift.up ⁻¹' ({ULift.up true} : Set (ULift.{0} Bool)) = ({true} : Set Bool) := by
        ext x
        simp
      rw [hp, TopologicalSpace.isOpen_top_iff] at hs
      rcases hs with hempty | hfull
      · have hm : true ∈ (∅ : Set Bool) := hempty ▸ Set.mem_singleton true
        exact hm
      · have hm : false ∈ ({true} : Set Bool) := hfull.symm ▸ Set.mem_univ false
        exact Bool.false_ne_true (Set.mem_singleton_iff.mp hm)
