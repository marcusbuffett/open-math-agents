import OMAStatements.S_mo_72928

open OMA.S_mo_72928
open scoped RightActions

theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  let A := MonoidAlgebra ℤ G
  let B := Additive (Abelianization G)
  let : Module ℤᵐᵒᵖ B := Module.compHom B (RingEquiv.toOpposite ℤ).symm.toRingHom
  let : IsCentralScalar ℤ B := ⟨fun _ _ => rfl⟩
  let T := TrivSqZeroExt ℤ B
  let pair (g : G) : T := (1, Additive.ofMul (Abelianization.of g))
  let χ : G →* T :=
    { toFun := pair
      map_one' := by
        change pair 1 = 1
        apply TrivSqZeroExt.ext
        · rfl
        · change Additive.ofMul (Abelianization.of (1 : G)) = 0
          rw [map_one]
          rfl
      map_mul' := by
        intro g h
        apply TrivSqZeroExt.ext
        · rfl
        · change Additive.ofMul (Abelianization.of (g * h)) =
            (pair g * pair h).snd
          rw [TrivSqZeroExt.snd_mul]
          change Additive.ofMul (Abelianization.of (g * h)) =
            (1 : ℤ) • Additive.ofMul (Abelianization.of h) +
              (MulOpposite.op (1 : ℤ)) • Additive.ofMul (Abelianization.of g)
          rw [one_smul, MulOpposite.op_one, one_smul, map_mul]
          exact add_comm (Additive.ofMul (Abelianization.of g) : B) (Additive.ofMul (Abelianization.of h)) }
  let F := MonoidAlgebra.lift ℤ T G χ
  have hF (a : A) : (F a).fst = augmentation G a := by
    have he : (TrivSqZeroExt.fstHom (S := ℤ) (R := ℤ) (M := B)).comp F = augmentation G := by
      apply MonoidAlgebra.algHom_ext
      · intro g
        simp [augmentation, F, MonoidAlgebra.lift_single, χ]
        rfl
      · ext
    exact DFunLike.congr_fun he a
  let D : A →ₗ[ℤ] B := (TrivSqZeroExt.sndHom ℤ B).comp F.toLinearMap
  have hD (g : G) : D (MonoidAlgebra.of ℤ G g) = Additive.ofMul (Abelianization.of g) := by
    change (F (MonoidAlgebra.of ℤ G g)).snd = _
    rw [MonoidAlgebra.lift_of]
    rfl
  let I := AugIdeal G
  let S := augSquare G
  let Q := I ⧸ S
  let q := S.mkQ
  have hkill : S ≤ (D.comp (AugIdeal G).subtype).ker := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨a, b, hab⟩
    change (F (z : A)).snd = 0
    rw [hab, map_mul, TrivSqZeroExt.snd_mul, hF, hF]
    have ha : augmentation G (a : A) = 0 := a.property
    have hb : augmentation G (b : A) = 0 := b.property
    rw [ha, hb]
    simp
  let out : Q →ₗ[ℤ] B := S.liftQ (D.comp (AugIdeal G).subtype) hkill
  have out_delta (g : G) : out (q (delta G g)) = Additive.ofMul (Abelianization.of g) := by
    change D (MonoidAlgebra.of ℤ G g - 1) = _
    rw [map_sub, hD]
    have h1 : D 1 = 0 := by change (F 1).snd = 0; rw [map_one]; rfl
    rw [h1, sub_zero]
  let into : G →* Multiplicative Q :=
    { toFun := fun g => Multiplicative.ofAdd (q (delta G g))
      map_one' := by
        change q (delta G 1) = 0
        have h : delta G 1 = 0 := by
          apply Subtype.ext
          change MonoidAlgebra.of ℤ G (1 : G) - 1 = 0
          rw [map_one, sub_self]
        simp [h]
      map_mul' := by
        intro g h
        change q (delta G (g * h)) = q (delta G g) + q (delta G h)
        have he : delta G (g * h) - (delta G g + delta G h) ∈ S := by
          refine Submodule.subset_span ⟨delta G g, delta G h, ?_⟩
          change MonoidAlgebra.of ℤ G (g * h) - 1 -
            ((MonoidAlgebra.of ℤ G g - 1) + (MonoidAlgebra.of ℤ G h - 1)) =
            (MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G h - 1)
          rw [map_mul]
          noncomm_ring
        have hzero := LinearMap.mem_ker.mp (show _ ∈ q.ker from by
          rwa [Submodule.ker_mkQ])
        rwa [map_sub, map_add, sub_eq_zero] at hzero }
  let back : B →ₗ[ℤ] Q := (MonoidHom.toAdditiveLeft (Abelianization.lift into)).toIntLinearMap
  have back_of (g : G) : back (Additive.ofMul (Abelianization.of g)) = q (delta G g) := by
    change Multiplicative.toAdd (Abelianization.lift into (Abelianization.of g)) = _
    rw [Abelianization.lift_apply_of]
    rfl
  let P : A →ₗ[ℤ] I :=
    (LinearMap.id - (LinearMap.toSpanSingleton ℤ A 1).comp (augmentation G).toLinearMap).codRestrict
      (AugIdeal G) fun a => by
        change augmentation G (a - augmentation G a • (1 : A)) = 0
        rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  have hP (g : G) : P (MonoidAlgebra.of ℤ G g) = delta G g := by
    apply Subtype.ext
    change MonoidAlgebra.of ℤ G g - augmentation G (MonoidAlgebra.of ℤ G g) • (1 : A) = _
    rw [MonoidAlgebra.lift_of, MonoidHom.one_apply, one_smul]
    rfl
  have hmaps : back.comp D = q.comp P := by
    apply (MonoidAlgebra.basis G ℤ).ext
    intro g
    change back (D (MonoidAlgebra.of ℤ G g)) = q (P (MonoidAlgebra.of ℤ G g))
    rw [hD, back_of, hP]
  let e : Q ≃+ B := AddEquiv.ofBijective out.toAddMonoidHom (by
    constructor
    · have hleft : Function.LeftInverse back out := by
        intro z
        obtain ⟨a, rfl⟩ := S.mkQ_surjective z
        change back (D (a : A)) = q a
        have hfix : P (a : A) = a := by
          apply Subtype.ext
          change (a : A) - augmentation G (a : A) • (1 : A) = a
          have h := a.property
          change augmentation G (a : A) = 0 at h
          rw [h, zero_smul, sub_zero]
        exact (LinearMap.congr_fun hmaps (a : A)).trans (congrArg q hfix)
      exact hleft.injective
    · intro x
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := commutator G) x.toMul
      refine ⟨q (delta G g), ?_⟩
      change out (q (delta G g)) = x
      rw [out_delta]
      exact hg)
  exact ⟨e, out_delta⟩
