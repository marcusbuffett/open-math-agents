import OMAStatements.S_mo_477164

open OMA.S_mo_477164
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Preadditive

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  constructor
  · intro T _ _ _ B C f
    constructor
    · rintro ⟨D, e, hf⟩
      have hf' : f = biprod.inl ≫ e.inv := by
        rw [← hf, Category.assoc, e.hom_inv_id, Category.comp_id]
      refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd,
        ?_, ?_, ?_⟩
      · simpa [← Category.assoc, hf]
      · simp
      · rw [hf', eq_sub_iff_add_eq]
        simp only [Category.assoc]
        rw [← comp_add, ← Category.assoc biprod.snd, ← Category.assoc biprod.fst,
          ← add_comp, add_comm (biprod.snd ≫ biprod.inr),
          biprod.total, Category.id_comp, e.hom_inv_id]
    · rintro ⟨r, D, i, p, hr, hi, hcomp⟩
      have hm : Mono i := mono_of_mono_fac hi
      have he : Epi p := epi_of_epi_fac hi
      have hfp : f ≫ p = 0 := by
        apply (cancel_mono i).1
        rw [Category.assoc, hcomp, comp_sub, Category.comp_id, ← Category.assoc, hr,
          Category.id_comp, sub_self, zero_comp]
      have hir : i ≫ r = 0 := by
        apply (cancel_epi p).1
        rw [← Category.assoc, hcomp, sub_comp, Category.id_comp, Category.assoc, hr,
          Category.comp_id, sub_self, comp_zero]
      let e : C ≅ B ⊞ D :=
        { hom := biprod.lift r p
          inv := biprod.desc f i
          hom_inv_id := by rw [biprod.lift_desc, hcomp, add_sub_cancel]
          inv_hom_id := by
            apply biprod.hom_ext'
            · simp [biprod.lift_eq, comp_add, ← Category.assoc, hr, hfp]
            · simp [biprod.lift_eq, comp_add, ← Category.assoc, hir, hi] }
      refine ⟨D, e, ?_⟩
      ext <;> simp [e, Category.assoc, hr, hfp]
  · intro T _ _ _ _ _ _ t ht
    have hsplit : IsSummandInclusion t.mor₁ ↔ t.mor₃ = 0 := by
      constructor
      · rintro ⟨D, e, he⟩
        have hm : Mono t.mor₁ := by
          have h : Mono (t.mor₁ ≫ e.hom) := he ▸ inferInstance
          exact mono_of_mono t.mor₁ e.hom
        exact t.mor₃_eq_zero_of_mono₁ ht hm
      · intro hz
        obtain ⟨e, he, _⟩ := exists_iso_binaryBiproduct_of_distTriang t ht hz
        exact ⟨t.obj₃, e, he⟩
    refine ⟨hsplit, ?_⟩
    intro n r hr hn
    let : IsIso (n • 𝟙 t.obj₁) := hn
    have h : t.mor₁ ≫ (r ≫ inv (n • 𝟙 t.obj₁)) = 𝟙 t.obj₁ := by
      rw [← Category.assoc, hr, IsIso.hom_inv_id]
    exact hsplit.2 (t.mor₃_eq_zero_of_mono₁ ht (mono_of_mono_fac h))
