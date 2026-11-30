import OMAStatements.S_mo_450121
import Mathlib

open CategoryTheory Set OMA.S_mo_450121

private def topPoint (X : TopCat.{0}) (p : X) : TopCat.of PUnit.{1} ⟶ X :=
  TopCat.ofHom ⟨fun _ ↦ p, continuous_const⟩

private theorem topTruth (X : TopCat.{0}) (f : X ⟶ sierpinski)
    (x : TopCat.of PUnit.{1} ⟶ X) :
    x ≫ f = yesTop ↔ f (x PUnit.unit) := by
  constructor
  · intro h
    have e := congrArg (fun g : TopCat.of PUnit.{1} ⟶ sierpinski ↦ g PUnit.unit) h
    exact e.mpr trivial
  · intro h
    ext p
    cases p
    exact propext ⟨fun _ ↦ trivial, fun _ ↦ h⟩

private def classify (X : TopCat.{0}) (U : Set X) (hU : IsOpen U) : X ⟶ sierpinski :=
  TopCat.ofHom ⟨fun x ↦ x ∈ U, isOpen_iff_continuous_mem.mp hU⟩

theorem OMA.solution : type_of% @OMA.S_mo_450121.main := by
  classical
  constructor
  · intro X
    constructor
    · intro h
      let f : X → (X ⟶ Prop) := fun i ↦ TypeCat.ofHom (fun x ↦ x = i)
      obtain ⟨s, hs⟩ := h X f (fun x ↦ ⟨x PUnit.unit, by ext a; cases a; simp [f, yesSet]⟩)
      have hu (x : X) : x ∈ s := by
        obtain ⟨i, hi, he⟩ := hs (TypeCat.ofHom (fun _ ↦ x))
        have h' := congrArg (fun g : PUnit.{1} ⟶ Prop ↦ g PUnit.unit) he
        have hxi : x = i := by simpa [f, yesSet, types_comp_apply] using h'
        simpa [hxi] using hi
      exact Finite.of_injective (fun x ↦ (⟨x, hu x⟩ : ↥s)) (by intro a b h; exact congrArg Subtype.val h)
    · intro h ι f hf
      let _ := Fintype.ofFinite X
      choose i hi using hf
      refine ⟨Finset.univ.image (fun x : X ↦ i (TypeCat.ofHom (fun _ ↦ x))), fun x ↦ ?_⟩
      have he : TypeCat.ofHom (fun _ : PUnit ↦ x PUnit.unit) = x := by ext a; cases a; rfl
      exact ⟨i x, Finset.mem_image.mpr ⟨x PUnit.unit, Finset.mem_univ _, congrArg i he⟩, hi x⟩
  · intro X
    rw [isCompact_iff_finite_subcover]
    constructor
    · intro h ι U hU hcover
      let f (i : ι) := classify X (U i) (hU i)
      have hc (x : TopCat.of PUnit.{1} ⟶ X) : ∃ i, x ≫ f i = yesTop := by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ (x PUnit.unit)))
        exact ⟨i, (topTruth X (f i) x).mpr hi⟩
      obtain ⟨s, hs⟩ := h ι f hc
      refine ⟨s, ?_⟩
      intro x _
      obtain ⟨i, hi, hxi⟩ := hs (topPoint X x)
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi,
        (topTruth X _ _).mp hxi⟩⟩
    · intro h ι f hf
      let U (i : ι) : Set X := {x | f i x}
      have hU (i : ι) : IsOpen (U i) :=
        continuous_Prop.mp (f i).hom.continuous
      have hc : (univ : Set X) ⊆ ⋃ i, U i := by
        intro x _
        obtain ⟨i, hi⟩ := hf (topPoint X x)
        exact mem_iUnion.mpr ⟨i, (topTruth X _ _).mp hi⟩
      obtain ⟨s, hs⟩ := h U hU hc
      refine ⟨s, fun x ↦ ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ (x PUnit.unit)))
      obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
      exact ⟨i, his, (topTruth X _ _).mpr hxi⟩
