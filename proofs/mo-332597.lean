import OMAStatements.S_mo_332597
import Mathlib

open OMA.S_mo_332597

open CategoryTheory HomotopicalAlgebra CategoryTheory.Limits

private abbrev discreteModel (C : Type) [Category C] [HasFiniteLimits C]
    [HasFiniteColimits C] : ModelCategory C := by
  letI : CategoryWithFibrations C := ⟨⊤⟩
  letI : CategoryWithCofibrations C := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences C := ⟨MorphismProperty.isomorphisms C⟩
  have hw : weakEquivalences C = MorphismProperty.isomorphisms C := rfl
  have hc : cofibrations C = ⊤ := rfl
  have hf : fibrations C = ⊤ := rfl
  have htc : trivialCofibrations C = MorphismProperty.isomorphisms C := by
    ext X Y f
    rw [mem_trivialCofibrations_iff, cofibration_iff, weakEquivalence_iff, hc, hw]
    simp
  have htf : trivialFibrations C = MorphismProperty.isomorphisms C := by
    ext X Y f
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff, hf, hw]
    simp
  refine
    { cm2 := by rw [hw]; infer_instance
      cm3a := by rw [hw]; infer_instance
      cm3b := by rw [hf]; exact ⟨fun _ _ => trivial⟩
      cm3c := by rw [hc]; exact ⟨fun _ _ => trivial⟩
      cm4a := ?_
      cm4b := ?_
      cm5a := ?_
      cm5b := ?_ }
  · intro A B X Y i p _ hi _
    have : IsIso i := (weakEquivalence_iff i).mp hi
    infer_instance
  · intro A B X Y i p _ _ hp
    have : IsIso p := (weakEquivalence_iff p).mp hp
    infer_instance
  · rw [htc, hf]
    exact ⟨fun f => ⟨⟨_, 𝟙 _, f, by simp, inferInstance, trivial⟩⟩⟩
  · rw [hc, htf]
    exact ⟨fun f => ⟨⟨_, f, 𝟙 _, by simp, trivial, inferInstance⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_332597.main := by
  let sm := discreteModel Square
  let tm := discreteModel Bool
  refine ⟨sm, tm, ⟨?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply Adjunction.mkOfHomEquiv
    refine
      { homEquiv := fun X Y =>
          { toFun := fun f => homOfLE (le_inf (leOfHom f).1 (leOfHom f).2)
            invFun := fun f =>
              homOfLE ⟨(leOfHom f).trans inf_le_left, (leOfHom f).trans inf_le_right⟩
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
        homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
        homEquiv_naturality_right := by intros; apply Subsingleton.elim }
  · intro h
    obtain ⟨R, ⟨adj⟩⟩ := h
    have f₁ : ULift.up (true, false) ⟶ R.obj false :=
      (adj.homEquiv _ _) (𝟙 false)
    have f₂ : ULift.up (false, true) ⟶ R.obj false :=
      (adj.homEquiv _ _) (𝟙 false)
    have g : ULift.up (true, true) ⟶ R.obj false := homOfLE ⟨(leOfHom f₁).1, (leOfHom f₂).2⟩
    have bad : true ⟶ false := (adj.homEquiv _ _).symm g
    exact (by decide : ¬ true ≤ false) (leOfHom bad)
  · intros
    exact ⟨trivial⟩
  · intro X Y f hf
    have : IsIso f := hf.2
    exact ⟨trivial, show IsIso (meetFunctor.map f) from inferInstance⟩
  · intros
    exact ⟨trivial⟩
  · intro X Y f hf
    have : IsIso f := hf.2
    exact ⟨trivial, show IsIso (meetFunctor.map f) from inferInstance⟩
