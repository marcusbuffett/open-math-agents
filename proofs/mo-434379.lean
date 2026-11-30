import OMAStatements.S_mo_434379

open OMA.S_mo_434379
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Preadditive

private theorem pushout_of_triangle {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A B C D : T} (l : A ⟶ C) (r : A ⟶ B) (p : C ⊞ B ⟶ D)
    (hp : Triangle.mk (biprod.lift l r) p (0 : D ⟶ A⟦(1 : ℤ)⟧) ∈ distTriang T) :
    IsPushout l r (biprod.inl ≫ p) (-(biprod.inr ≫ p)) := by
  have he : Epi p := Triangle.epi₂ _ hp rfl
  refine IsPushout.mk' ?_ ?_ ?_
  · have h : biprod.lift l r ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hp
    rw [biprod.lift_eq, add_comp, add_eq_zero_iff_eq_neg] at h
    simpa only [Category.assoc, comp_neg] using h
  · intro W φ ψ h₁ h₂
    apply (cancel_epi p).1
    apply biprod.hom_ext'
    · simpa only [Category.assoc] using h₁
    · simpa only [neg_comp, neg_inj, Category.assoc] using h₂
  · intro W a b hab
    have hzero : biprod.lift l r ≫ biprod.desc a (-b) = 0 := by
      simp only [biprod.lift_desc, comp_neg, ← hab, add_neg_cancel]
    obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ _ hp (biprod.desc a (-b)) hzero
    change D ⟶ W at q
    change biprod.desc a (-b) = p ≫ q at hq
    refine ⟨q, ?_, ?_⟩
    · rw [Category.assoc, ← hq, biprod.inl_desc]
    · rw [neg_comp, Category.assoc, ← hq, biprod.inr_desc, neg_neg]

theorem OMA.solution : type_of% @OMA.S_mo_434379.main := by
  intro T _ _ _ _ _ _ _ A B C D l r g f hcomm
  let a := biprod.lift l r
  let b := biprod.desc g (-f)
  constructor
  · intro h
    have hpo := pushout_of_triangle l r b h
    have hm : Mono a := Triangle.mono₁ _ h rfl
    let : IsSplitMono a := isSplitMono_of_mono a
    let p := retraction a
    refine ⟨?_, biprod.inl ≫ p, biprod.inr ≫ p, ?_⟩
    · simpa [b] using hpo
    · simpa only [biprod.lift_eq, add_comp, Category.assoc, a] using
        (show a ≫ p = 𝟙 A from IsSplitMono.id a)
  · rintro ⟨hs, p, q, hpq⟩
    have hm : Mono a := mono_of_mono_fac
      (show a ≫ biprod.desc p q = 𝟙 A from (biprod.lift_desc).trans hpq)
    obtain ⟨D', b', c', hT'⟩ := distinguished_cocone_triangle a
    have hzero : c' = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ hT' hm
    subst c'
    have hs' := pushout_of_triangle l r b' hT'
    let e := hs.isoIsPushout _ _ hs'
    have hb : b ≫ e.hom = b' := by
      apply biprod.hom_ext'
      · simpa [b, e] using hs.inl_isoIsPushout_hom _ _ hs'
      · have hh := hs.inr_isoIsPushout_hom _ _ hs'
        simpa [b, e, Category.assoc, neg_comp] using congrArg Neg.neg hh
    exact isomorphic_distinguished _ hT' _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e
        (by change a ≫ 𝟙 _ = 𝟙 _ ≫ a; simp)
        (by change b ≫ e.hom = 𝟙 _ ≫ b'; simpa only [Category.id_comp] using hb)
        (by change (0 : D ⟶ A⟦(1 : ℤ)⟧) ≫ _ = e.hom ≫ 0; rw [comp_zero]; exact zero_comp))
