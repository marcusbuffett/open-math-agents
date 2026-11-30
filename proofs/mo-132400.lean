import OMAStatements.S_mo_132400

open OMA.S_mo_132400 IsLocalRing Matrix Polynomial

private theorem diagonalize {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (d : Fin n → K) (hd : Function.Injective d)
    (h : M.charpoly = ∏ i, (X - C (d i))) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, M = P.val * diagonal d * (P⁻¹).val := by
  classical
  let L : Module.End K (Fin n → K) := M.mulVecLin
  have hvec (i : Fin n) : ∃ v, L.HasEigenvector (d i) v := by
    apply Module.End.HasEigenvalue.exists_hasEigenvector
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change M.mulVecLin.charpoly.eval (d i) = 0
    rw [Matrix.charpoly_mulVecLin, h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp
  choose v hv using hvec
  let P : Matrix (Fin n) (Fin n) K := fun i j => v j i
  have hP : IsUnit P := by
    apply (P.isUnit_iff_isUnit_det).mpr
    apply isUnit_iff_ne_zero.mpr
    apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    exact L.eigenvectors_linearIndependent' d hd v hv
  have hmul : M * P = P * diagonal d := by
    ext i j
    have h' := congrFun (Module.End.mem_eigenspace_iff.mp (hv j).1) i
    rw [Matrix.mul_diagonal, mul_comm]
    exact h'
  refine ⟨hP.unit, ?_⟩
  calc
    M = M * hP.unit.val * (hP.unit⁻¹).val := (hP.unit.mul_inv_cancel_right M).symm
    _ = _ := by rw [hP.unit_spec, hmul]

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  intro R _ _ _ _ _ n M _ h
  classical
  let f := residue R
  obtain ⟨V, Mbar, htri, hd, hM⟩ := h
  let d (i : Fin n) := Mbar i i
  change Function.Injective d at hd
  change f.mapMatrix M.val = _ at hM
  have hpmap : M.val.charpoly.map f = ∏ i, (X - C (d i)) := by
    rw [← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, hM, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj, Matrix.charpoly_of_isUpperTriangular _ htri]
  obtain ⟨P, hM⟩ := diagonalize (f.mapMatrix M.val) d hd
    (by simpa only [RingHom.mapMatrix_apply, Matrix.charpoly_map] using hpmap)
  have hsimple (i : Fin n) : (M.val.charpoly.map f).eval (d i) = 0 ∧
      (M.val.charpoly.map f).derivative.eval (d i) ≠ 0 := by
    rw [hpmap, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    constructor
    · simp
    · simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (hd he).symm
  have hlift (i : Fin n) : ∃ r : R, M.val.charpoly.eval r = 0 ∧ f r = d i := by
    obtain ⟨a, ha⟩ := residue_surjective (R := R) (d i)
    change f a = d i at ha
    have hz : f (M.val.charpoly.eval a) = 0 := by
      rw [← Polynomial.eval_map_apply, ha]
      exact (hsimple i).1
    have hd' : IsUnit ((Ideal.Quotient.mk (maximalIdeal R)) (M.val.charpoly.derivative.eval a)) := by
      change IsUnit (f (M.val.charpoly.derivative.eval a))
      apply isUnit_iff_ne_zero.mpr
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, ha]
      exact (hsimple i).2
    obtain ⟨r, hr, hra⟩ := HenselianRing.is_henselian M.val.charpoly
      (Matrix.charpoly_monic _) a ((residue_eq_zero_iff _).mp hz) hd'
    have he := (residue_eq_zero_iff _).mpr hra
    change f (r - a) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact ⟨r, hr, he.trans ha⟩
  choose r hr hres using hlift
  let T (i : Fin n) : Matrix (Fin n) (Fin n) R := diagonal (fun _ => r i) - M.val
  have hdet (i : Fin n) : (T i).det = 0 :=
    (Matrix.eval_charpoly M.val (r i)).symm.trans (hr i)
  let Δ (i : Fin n) : Matrix (Fin n) (Fin n) (ResidueField R) :=
    diagonal (fun j => d i - d j)
  have hPinv : P.val * (P⁻¹).val = 1 := P.mul_inv
  have hT (i : Fin n) : f.mapMatrix (T i) = P.val * Δ i * (P⁻¹).val := by
    have hdi : f.mapMatrix (diagonal fun _ : Fin n => r i) = diagonal (fun _ => d i) := by
      rw [RingHom.mapMatrix_apply, Matrix.diagonal_map f.map_zero]
      simp only [hres i]
    have hc : (diagonal fun _ : Fin n => d i) =
        P.val * (diagonal fun _ : Fin n => d i) * (P⁻¹).val := by
      rw [← Matrix.scalar_apply, ← (Matrix.scalar_commute (d i) (fun _ => mul_comm _ _) P.val).eq,
        Matrix.mul_assoc, hPinv, Matrix.mul_one]
    change f.mapMatrix (diagonal (fun _ => r i) - M.val) = _
    rw [map_sub, hdi, hM, hc, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
  have hadj (i : Fin n) : f.mapMatrix (T i).adjugate * P.val = P.val * (Δ i).adjugate := by
    have hPleft : (P⁻¹).val * P.val = 1 := P.inv_mul
    have hI : (P⁻¹).val.det * P.val.det = 1 := by
      rw [← Matrix.det_mul, hPleft, Matrix.det_one]
    have hInvAdj : (P⁻¹).val.adjugate = (P⁻¹).val.det • P.val := by
      calc
        _ = P.val * ((P⁻¹).val * (P⁻¹).val.adjugate) := by
          rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [RingHom.map_adjugate, hT, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      Matrix.mul_assoc _ _ P.val, Matrix.mul_assoc _ ((P.val).adjugate) P.val,
      Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, hInvAdj,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul]
  let U : Matrix (Fin n) (Fin n) R := fun i j => Classical.choose (residue_surjective (P.val i j))
  have hU : f.mapMatrix U = P.val := by
    ext i j
    exact Classical.choose_spec (residue_surjective (P.val i j))
  let Q : Matrix (Fin n) (Fin n) R := fun i j => ((T j).adjugate * U) i j
  let c (j : Fin n) := ∏ k ∈ Finset.univ.erase j, (d j - d k)
  have hc (j : Fin n) : c j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hk).1 (hd e).symm
  have hQ : f.mapMatrix Q = P.val * diagonal c := by
    ext i j
    change f (((T j).adjugate * U) i j) = _
    change f.mapMatrix ((T j).adjugate * U) i j = _
    rw [map_mul, hU, hadj]
    simp [Δ, c, Matrix.adjugate_diagonal, Matrix.mul_diagonal]
  have hunit : IsUnit Q := by
    apply (Matrix.isUnit_iff_isUnit_det Q).mpr
    apply (residue_ne_zero_iff_isUnit Q.det).mp
    change f Q.det ≠ 0
    rw [RingHom.map_det, hQ, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ => hc j)
  have hQmul : M.val * Q = Q * diagonal r := by
    ext i j
    have hz : T j * ((T j).adjugate * U) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_mul]
    have hz' := congrArg (fun N : Matrix (Fin n) (Fin n) R => N i j) hz
    change ((diagonal (fun _ : Fin n => r j) - M.val) * ((T j).adjugate * U)) i j = 0 at hz'
    rw [sub_mul, Matrix.sub_apply, Matrix.diagonal_mul, sub_eq_zero] at hz'
    rw [Matrix.mul_diagonal, mul_comm]
    exact hz'.symm
  refine ⟨hunit.unit, r, ?_⟩
  calc
    M.val = (M.val * hunit.unit.val) * (hunit.unit⁻¹).val := by
      exact (hunit.unit.mul_inv_cancel_right M.val).symm
    _ = hunit.unit.val * diagonal r * (hunit.unit⁻¹).val := by rw [hunit.unit_spec, hQmul]
