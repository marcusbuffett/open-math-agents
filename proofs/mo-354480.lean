import OMAStatements.S_mo_354480
import Mathlib

open CategoryTheory Limits OMA.S_mo_354480

theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ D _ L R a Y
  have nat {A B : C} (h : A ⟶ B) :
      h ≫ a.unit.app B = a.unit.app A ≫ R.map (L.map h) := by
    exact a.unit.naturality h
  have comparison (X : C) (g : L.obj X ⟶ L.obj Y) :
      g ≫ L.map (a.unit.app Y) = L.map (a.unit.app X) ≫ L.map (R.map g) ↔
        (a.homEquiv X (L.obj Y) g) ≫ a.unit.app (R.obj (L.obj Y)) =
          (a.homEquiv X (L.obj Y) g) ≫ R.map (L.map (a.unit.app Y)) := by
    rw [← (a.homEquiv X _).injective.eq_iff,
      a.homEquiv_naturality_right]
    have rhs :
        a.homEquiv X (L.obj (R.obj (L.obj Y)))
          (L.map (a.unit.app X) ≫ L.map (R.map g)) =
          a.homEquiv X (L.obj Y) g ≫ a.unit.app (R.obj (L.obj Y)) := by
      simp only [Adjunction.homEquiv_apply, Functor.map_comp]
      rw [← Category.assoc, ← @nat X (R.obj (L.obj X)) (a.unit.app X), Category.assoc,
        ← @nat (R.obj (L.obj X)) (R.obj (L.obj Y)) (R.map g), Category.assoc]
    change _ = a.homEquiv X (L.obj (R.obj (L.obj Y))) _ ↔ _
    rw [rhs, eq_comm]
  have factor (X : C) (f : X ⟶ Y) (g : L.obj X ⟶ L.obj Y) :
      L.map f = g ↔ f ≫ a.unit.app Y = a.homEquiv X (L.obj Y) g := by
    rw [← (a.homEquiv X (L.obj Y)).injective.eq_iff]
    simp only [Adjunction.homEquiv_apply]
    rw [← @nat X Y f]
  constructor
  · rintro ⟨h⟩ X g hg
    have hc := (comparison X g).mp hg
    let s := Fork.ofι (a.homEquiv X (L.obj Y) g) hc
    have hk : h.lift s ≫ a.unit.app Y = a.homEquiv X (L.obj Y) g :=
      Fork.IsLimit.lift_ι h
    refine ⟨h.lift s, (factor X _ _).mpr hk, fun f hf => ?_⟩
    exact Fork.IsLimit.hom_ext h (((factor X _ _).mp hf).trans hk.symm)
  · intro h
    have lifts (s : Fork (a.unit.app (R.obj (L.obj Y))) (R.map (L.map (a.unit.app Y)))) :
        ∃! f : s.pt ⟶ Y, f ≫ a.unit.app Y = s.ι := by
      let e := a.homEquiv s.pt (L.obj Y)
      have hc : e (e.symm s.ι) = s.ι := e.apply_symm_apply _
      obtain ⟨f, hf, hu⟩ := h s.pt (e.symm s.ι)
        ((comparison _ _).mpr (by rw [hc]; exact s.condition))
      refine ⟨f, ?_, fun k hk => hu k ((factor _ _ _).mpr (hk.trans hc.symm))⟩
      exact ((factor _ _ _).mp hf).trans hc
    exact ⟨Fork.IsLimit.mk _ (fun s => (lifts s).choose)
      (fun s => (lifts s).choose_spec.1)
      (fun s m hm => (lifts s).choose_spec.2 m hm)⟩
