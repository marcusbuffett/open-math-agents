import OMAStatements.S_mo_323166


open OMA.S_mo_323166
open scoped DualNumber DirectSum

private theorem point_lifts {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (p : A →ₐ[K] K) : Nonempty (LiftAt p ≃ DerivationAt p) := by
  let toDeriv : LiftAt p → DerivationAt p := fun f =>
    ⟨(TrivSqZeroExt.sndHom K K).comp f.val.toLinearMap, fun a b => by
      change (f.val (a * b)).snd = _
      rw [map_mul, DualNumber.snd_mul, f.property, f.property]
      rfl⟩
  let toLift : DerivationAt p → LiftAt p := fun D => by
    have h1 : D.val 1 = 0 := by
      have hh := D.property 1 1
      simp only [mul_one, map_one, one_mul] at hh
      linear_combination -hh
    have hscalar (r : K) : D.val (algebraMap K A r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    refine ⟨{
      toFun := fun a => ⟨p a, D.val a⟩
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by
        ext
        · exact p.map_mul a b
        · exact D.property a b
      map_zero' := by ext <;> simp
      map_add' := fun a b => by
        ext
        · exact p.map_add a b
        · exact D.val.map_add a b
      commutes' := fun r => by
        ext
        · exact p.commutes r
        · exact hscalar r
    }, fun _ => rfl⟩
  refine ⟨⟨toDeriv, toLift, ?_, ?_⟩⟩
  · intro f
    apply Subtype.ext
    ext a
    · exact (f.property a).symm
    · rfl
  · intro D
    apply Subtype.ext
    ext a
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  refine ⟨fun {_ _} _ _ _ p => point_lifts p, ?_⟩
  intro K hK M hM hMod d hdd
  let V := ⨁ i, M i
  let D : Module.End K V := DirectSum.toModule K ℤ V
    fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i)
  have hD (i : ℤ) (x : M i) :
      D (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) :=
    DirectSum.toModule_lof K i x
  have hsq : D * D = 0 := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change D (D (DirectSum.lof K ℤ M i x)) = 0
    rw [hD, hD, hdd, map_zero]
  let e := DualNumber.lift ⟨(Algebra.ofId K (Module.End K V), D), hsq,
    fun a => (Algebra.commutes a D).symm⟩
  have he : e DualNumber.eps = D := DualNumber.lift_apply_eps _
  refine ⟨e, fun i x => by rw [he, hD], fun r hr => ?_⟩
  apply DualNumber.algHom_ext
  rw [he]
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  exact (hr i x).trans (hD i x).symm
