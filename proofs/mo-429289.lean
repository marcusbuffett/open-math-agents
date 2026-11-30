import OMAStatements.S_mo_429289

open OMA.S_mo_429289 Polynomial
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp b P Q
  classical
  have hirr : Irreducible (cyclotomic n ℤ) := by
    apply (cyclotomic.monic n ℤ).irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.mpr
    simpa only [map_cyclotomic] using cyclotomic.irreducible_rat hn
  let : IsDomain (CycloInt n) := AdjoinRoot.isDomain_of_prime hirr.prime
  have hd : P.det ≠ 0 := by
    change (Algebra.leftMulMatrix b p).det ≠ 0
    rw [← Algebra.norm_eq_matrix_det b]
    exact (Algebra.norm_ne_zero_iff_of_basis b).mpr hp
  constructor
  · rintro ⟨u, rfl⟩
    have heq : b.repr (p * (u : CycloInt n)) = P *ᵥ b.repr (u : CycloInt n) :=
      (Algebra.leftMulMatrix_mulVec_repr b p u).symm
    refine ⟨fun i => ⟨b.repr (u : CycloInt n) i, ?_⟩, ?_⟩
    · rw [heq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    · change (Algebra.leftMulMatrix b (p * (u : CycloInt n))).det.natAbs = P.det.natAbs
      rw [map_mul, Matrix.det_mul, Int.natAbs_mul]
      have hu : IsUnit (Algebra.leftMulMatrix b (u : CycloInt n)).det :=
        (u.isUnit.map (Algebra.leftMulMatrix b).toMonoidHom).map (Matrix.detMonoidHom)
      rw [Int.isUnit_iff_natAbs_eq.mp hu, mul_one]
  · rintro ⟨hdiv, hnorm⟩
    choose c hc using hdiv
    let a := b.equivFun.symm c
    have ha (i) : b.repr a i = c i := by simpa [a] using congrFun (b.equivFun.apply_symm_apply c) i
    have ha' : P.adjugate *ᵥ b.repr q = P.det • (b.repr a : _ → ℤ) := by
      funext i
      rw [hc i, Pi.smul_apply, ha i, smul_eq_mul]
    have hm := congrArg P.mulVec ha'
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Algebra.leftMulMatrix_mulVec_repr] at hm
    have he : q = p * a := by
      apply b.equivFun.injective
      funext i
      have hi := congrFun hm i
      exact mul_left_cancel₀ hd hi
    have hunit : IsUnit (Algebra.leftMulMatrix b a) := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      apply Int.isUnit_iff_natAbs_eq.mpr
      change (Algebra.leftMulMatrix b q).det.natAbs = P.det.natAbs at hnorm
      rw [he, map_mul, Matrix.det_mul, Int.natAbs_mul] at hnorm
      have hpos : 0 < P.det.natAbs := Int.natAbs_pos.mpr hd
      exact Nat.eq_of_mul_eq_mul_left hpos (hnorm.trans (mul_one _).symm)
    obtain ⟨T, hT⟩ := isUnit_iff_exists_inv.mp hunit
    have hprod := congrArg (fun M => Matrix.mulVec M (b.repr (1 : CycloInt n))) hT
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hprod
    let v := b.equivFun.symm (T *ᵥ b.repr (1 : CycloInt n))
    have hv : (b.repr v : _ → ℤ) = T *ᵥ b.repr (1 : CycloInt n) := b.equivFun.apply_symm_apply _
    rw [← hv, Algebra.leftMulMatrix_mulVec_repr] at hprod
    have hav : a * v = 1 := b.equivFun.injective hprod
    obtain ⟨u, hu⟩ := (isUnit_iff_exists_inv.mpr ⟨v, hav⟩ : IsUnit a)
    exact ⟨u, by rw [hu, ← he]⟩
