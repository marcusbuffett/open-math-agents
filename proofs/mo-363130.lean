import OMAStatements.S_mo_363130

open OMA.S_mo_363130
open CategoryTheory CategoryTheory.Limits Opposite

private theorem dual_colimit {K J : Type} [Field K] [SmallCategory J]
    {D : J ⥤ ModuleCat.{0} K} (L : Cone D) (hL : IsLimit L)
    (hD : ∀ j, FiniteDimensional K (D.obj j)) [FiniteDimensional K L.pt] :
    Nonempty (IsColimit ((linearDual K).mapCocone L.op)) := by
  have (j : J) : FiniteDimensional K (D.obj j) := hD j
  let transpose {A B : ModuleCat.{0} K} [FiniteDimensional K A]
      (f : Module.Dual K A →ₗ[K] B) : Module.Dual K B →ₗ[K] A :=
    (Module.evalEquiv K A).symm.toLinearMap.comp f.dualMap
  have transpose_spec {A B : ModuleCat.{0} K} [FiniteDimensional K A]
      (f : Module.Dual K A →ₗ[K] B) (y : Module.Dual K B) (x : Module.Dual K A) :
      x (transpose f y) = y (f x) := by
    exact Module.apply_evalEquiv_symm_apply K A x (f.dualMap y)
  let reverse (S : Cocone (D.op ⋙ linearDual K)) : Cone D :=
    { pt := ModuleCat.of K (Module.Dual K S.pt)
      π :=
        { app := fun j => ModuleCat.ofHom (transpose (A := D.obj j) (B := S.pt) (S.ι.app (op j)).hom)
          naturality := by
            intro i j f
            simp only [Functor.const_obj_map]
            symm
            apply ModuleCat.hom_ext
            ext y
            change Module.Dual K S.pt at y
            apply (Module.evalEquiv K (D.obj j)).injective
            ext x
            change x ((D.map f).hom (transpose (A := D.obj i) (B := S.pt) (S.ι.app (op i)).hom y)) =
              x (transpose (A := D.obj j) (B := S.pt) (S.ι.app (op j)).hom y)
            rw [← LinearMap.dualMap_apply, transpose_spec (A := D.obj i) (B := S.pt),
              transpose_spec (A := D.obj j) (B := S.pt)]
            have h := S.w f.op
            exact congrArg (fun g => y (g.hom x)) h } }
  let generators : Set (Module.Dual K L.pt) :=
    {x | ∃ (j : J) (φ : Module.Dual K (D.obj j)), (L.π.app j).hom.dualMap φ = x}
  have hspan : Submodule.span K generators = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    have hex : ∃ j, (L.π.app j).hom z ≠ 0 := by
      by_contra! hall
      have hzero : ModuleCat.ofHom (LinearMap.toSpanSingleton K L.pt z) = 0 := by
        apply hL.hom_ext
        intro j
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp only [CategoryTheory.Limits.zero_comp]
        change (L.π.app j).hom (r • z) = 0
        rw [map_smul, hall, smul_zero]
      apply hz
      have hh := congrArg (fun g : ModuleCat.of K K ⟶ L.pt => g.hom 1) hzero
      simpa using hh
    obtain ⟨j, hj⟩ := hex
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hj
    exact ⟨_, ⟨j, φ, rfl⟩, hφ⟩
  let eval (S : Cocone (D.op ⋙ linearDual K)) := Module.Dual.eval K (↑S.pt : Type)
  let adj (S : Cocone (D.op ⋙ linearDual K)) := (hL.lift (reverse S)).hom.dualMap
  have adj_spec (S : Cocone (D.op ⋙ linearDual K)) (j : J) (x : Module.Dual K (D.obj j)) :
      adj S ((L.π.app j).hom.dualMap x) = eval S ((S.ι.app (op j)).hom x) := by
    apply LinearMap.ext
    intro y
    change x ((L.π.app j).hom ((hL.lift (reverse S)).hom y)) =
      y ((S.ι.app (op j)).hom x)
    have h := congrArg (fun g => g.hom y) (hL.fac (reverse S) j)
    change (L.π.app j).hom ((hL.lift (reverse S)).hom y) =
      transpose (A := D.obj j) (B := S.pt) (S.ι.app (op j)).hom y at h
    rw [h, transpose_spec]
  have hmem (S : Cocone (D.op ⋙ linearDual K)) (x) : adj S x ∈ (eval S).range := by
    suffices h : Submodule.span K generators ≤ Submodule.comap (adj S) (eval S).range by
      apply h
      rw [hspan]
      trivial
    apply Submodule.span_le.mpr
    rintro _ ⟨j, φ, rfl⟩
    change adj S ((L.π.app j).hom.dualMap φ) ∈ (eval S).range
    rw [adj_spec]
    exact LinearMap.mem_range_self _ _
  let descend (S : Cocone (D.op ⋙ linearDual K)) :
      Module.Dual K L.pt →ₗ[K] S.pt :=
    (LinearEquiv.ofInjective (eval S) (Module.eval_apply_injective K)).symm.toLinearMap.comp
      ((adj S).codRestrict (eval S).range (hmem S))
  have descend_spec (S : Cocone (D.op ⋙ linearDual K)) (x : Module.Dual K L.pt) :
      eval S (descend S x) = adj S x := by
    exact congrArg Subtype.val
      ((LinearEquiv.ofInjective (eval S) (Module.eval_apply_injective K)).apply_symm_apply
        ⟨adj S x, hmem S x⟩)
  refine ⟨{ desc := fun S => ModuleCat.ofHom (descend S), fac := ?_, uniq := ?_ }⟩
  · intro S j
    obtain ⟨j⟩ := j
    apply ModuleCat.hom_ext
    ext x
    apply (Module.eval_apply_injective K)
    change eval S (descend S ((L.π.app j).hom.dualMap x)) =
      eval S ((S.ι.app (op j)).hom x)
    rw [descend_spec, adj_spec]
  · intro S m hm
    have hl : ModuleCat.ofHom (transpose (A := L.pt) (B := S.pt) m.hom) = hL.lift (reverse S) := by
      apply hL.uniq (reverse S)
      intro j
      apply ModuleCat.hom_ext
      ext y
      change Module.Dual K S.pt at y
      apply (Module.evalEquiv K (D.obj j)).injective
      ext x
      change x ((L.π.app j).hom (transpose (A := L.pt) (B := S.pt) m.hom y)) =
        x (transpose (A := D.obj j) (B := S.pt) (S.ι.app (op j)).hom y)
      rw [← LinearMap.dualMap_apply, transpose_spec (A := L.pt) (B := S.pt),
        transpose_spec (A := D.obj j) (B := S.pt)]
      exact congrArg (fun g => y (g.hom x)) (hm (op j))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Module.Dual K L.pt at x
    apply (Module.eval_apply_injective K)
    change eval S (m.hom x) = eval S (descend S x)
    rw [descend_spec]
    apply LinearMap.ext
    intro y
    change y (m.hom x) = x ((hL.lift (reverse S)).hom y)
    rw [← transpose_spec (A := L.pt) (B := S.pt) m.hom, ← hl]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hf hL
  obtain ⟨hL⟩ := hL
  refine ⟨HomologicalComplex.isColimitOfEval _ _ fun i => ?_⟩
  let F := HomologicalComplex.eval (ModuleCat.{0} K) c i
  let C := F.mapCone L
  have hC : IsLimit C := isLimitOfPreserves F hL
  let : FiniteDimensional K C.pt := hf i
  have h := dual_colimit C hC (fun j => hD j i)
  exact h.some
