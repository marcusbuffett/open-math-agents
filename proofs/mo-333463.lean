import OMAStatements.S_mo_333463

open OMA.S_mo_333463
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits MonoidalCategory

private theorem unit_comp_comm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  let U := 𝟙_ C
  have h : (λ_ U) = (ρ_ U) := Iso.ext unitors_equal
  have hr (a : U ⟶ U) :
      (λ_ U).inv ≫ (a ▷ U) = a ≫ (λ_ U).inv := by
    rw [h, rightUnitor_inv_naturality]
  have hl (a : U ⟶ U) :
      (λ_ U).inv ≫ (U ◁ a) = a ≫ (λ_ U).inv :=
    (leftUnitor_inv_naturality a).symm
  calc
    f ≫ g = (λ_ U).inv ≫ (f ▷ U) ≫ (U ◁ g) ≫ (λ_ U).hom := by
      rw [← Category.assoc (λ_ U).inv, hr f, Category.assoc,
        ← Category.assoc (λ_ U).inv, hl g]
      simp
    _ = (λ_ U).inv ≫ (U ◁ g) ≫ (f ▷ U) ≫ (λ_ U).hom := by
      rw [whisker_exchange_assoc]
    _ = g ≫ f := by
      rw [← Category.assoc (λ_ U).inv, hl g, Category.assoc,
        ← Category.assoc (λ_ U).inv, hr f]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_333463.main := by
  intro K _ C _ _ _ _ _ n S _ _ e
  let U := 𝟙_ C
  have hcomm (f g : End U) : f * g = g * f := unit_comp_comm g f
  refine ⟨hcomm, ?_⟩
  let _ : CommRing (End U) := { (inferInstance : Ring (End U)) with mul_comm := hcomm }
  have hred : IsReduced (End U) := by
    constructor
    intro f hf
    obtain ⟨m, hm⟩ := hf
    have hpart (i : Fin n) : biproduct.ι S i ≫ e.inv ≫ f = 0 := by
      let a : S i ⟶ U := biproduct.ι S i ≫ e.inv
      let b : U ⟶ S i := e.hom ≫ biproduct.π S i
      let d : End (S i) := a ≫ f ≫ b
      have hab : a ≫ b = 𝟙 _ := by simp [a, b]
      have had : a ≫ f = d ≫ a := by
        calc
          a ≫ f = a ≫ (b ≫ a) ≫ f := by simp [← Category.assoc, hab]
          _ = a ≫ f ≫ b ≫ a := by rw [unit_comp_comm (b ≫ a) f]
          _ = d ≫ a := by simp [d]
      have hpow (k : ℕ) : a ≫ (f ^ k : End U) = (d ^ k : End (S i)) ≫ a := by
        induction k with
        | zero => simp [End.one_def]
        | succ k ih =>
          rw [pow_succ', pow_succ', End.mul_def, End.mul_def, ← Category.assoc, ih]
          simp only [Category.assoc, had]
      have hd : d ^ m = 0 := by
        have hh := congrArg (fun z : S i ⟶ U => z ≫ b) (hpow m)
        simpa only [hm, Category.assoc, Limits.comp_zero, Limits.zero_comp, hab,
          Category.comp_id] using hh.symm
      have hd₀ : d = 0 := by
        by_contra h
        have hu : IsUnit d := (isUnit_iff_isIso _).mpr (isIso_of_hom_simple h)
        exact not_isUnit_zero (hd ▸ hu.pow m)
      simpa [a, d, hd₀] using had
    have hzero : e.inv ≫ f = 0 := by
      apply biproduct.hom_ext'
      intro i
      simpa using hpart i
    change (f : U ⟶ U) = 0
    calc
      f = e.hom ≫ e.inv ≫ f := by simp
      _ = 0 := by simp [hzero]
  let _ := hred
  let _ : IsArtinianRing (End U) := IsArtinianRing.of_finite K _
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (End U)
