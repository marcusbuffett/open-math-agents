import OMAStatements.S_mo_353230

open Matrix OMA.S_mo_353230
open scoped BigOperators ComplexOrder

private theorem qform_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [← star_dotProduct (M *ᵥ v) v, star_mulVec, ← dotProduct_mulVec]

private theorem skew_re_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : Sᴴ = -S)
    (v : Fin n → ℂ) : (star v ⬝ᵥ (S *ᵥ v)).re = 0 := by
  have h := congrArg Complex.re (qform_star S v)
  simp only [hS, neg_mulVec, dotProduct_neg, Complex.neg_re, Complex.star_def,
    Complex.conj_re] at h
  linarith

private theorem upper_root_re {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hS : Sᴴ = -S) (α : ℝ)
    (hα : ∀ z ∈ A.charpoly.roots, z.re ≤ α)
    (z : ℂ) (hz : z ∈ (A + S).charpoly.roots) : z.re ≤ α := by
  have em : z ∈ spectrum ℂ (A + S).toLin' := by
    rw [Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v, hv⟩ := (Module.End.HasEigenvalue.of_mem_spectrum em).exists_hasEigenvector
  have hvec : (A + S) *ᵥ v = z • v := hv.apply_eq_smul
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hdiag : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.spectral_theorem
  have hU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiagpos : (diagonal (fun i => ((α - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    have hm : (hA.eigenvalues i : ℂ) ∈ A.charpoly.roots := by
      rw [hA.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    have hi := hα _ hm
    simpa using sub_nonneg.mpr (show hA.eigenvalues i ≤ α from hi)
  have hpos : ((α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).PosSemidef := by
    have he : (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - D =
        diagonal (fun i => ((α - hA.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h, D]
    have hh := hdiagpos.mul_mul_conjTranspose_same U
    rw [← he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, hU, ← hdiag] at hh
    exact hh
  let q := star v ⬝ᵥ v
  have hq : 0 < q := Matrix.dotProduct_star_self_pos_iff.mpr hv.2
  have hqr : 0 < q.re := (Complex.lt_def.mp hq).1
  have hqi : q.im = 0 := by
    simpa using (Complex.lt_def.mp hq).2.symm
  have hreal := hpos.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ (((α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *ᵥ v)).re at hreal
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hreal
  have he : (star v ⬝ᵥ (A *ᵥ v)).re = z.re * q.re := by
    have hi := congrArg (fun w => (star v ⬝ᵥ w).re) hvec
    simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, skew_re_zero S hS,
      add_zero, dotProduct_smul, smul_eq_mul, Complex.mul_re, ← show q = star v ⬝ᵥ v from rfl,
      hqi, mul_zero, sub_zero] at hi
    exact hi
  rw [he] at hreal
  exact le_of_mul_le_mul_right (sub_nonneg.mp hreal) hqr

theorem OMA.solution : type_of% @OMA.S_mo_353230.main := by
  intro n hn A S hA hS α _ hα
  classical
  let X := complexify A
  let Y := complexify S
  have hX : X.IsHermitian := by
    ext i j
    have e : A j i = A i j := congrFun (congrFun hA i) j
    simp [X, complexify, Matrix.conjTranspose_apply, e]
  have hY : Yᴴ = -Y := by
    ext i j
    have e' : S j i = -S i j := congrFun (congrFun hS i) j
    simp [Y, complexify, Matrix.conjTranspose_apply, e']
  have hXY : complexify (A + S) = X + Y := by ext; simp [X, Y, complexify]
  let roots := (X + Y).charpoly.roots
  have hcard : roots.card = n := by
    exact ((Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans
      (by simp))
  have hne : roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
    exact hn
  obtain ⟨μ, hm, hmax⟩ := Finset.exists_max_image roots.toFinset Complex.re hne
  have hm' : μ ∈ roots := Multiset.mem_toFinset.mp hm
  have hμ := upper_root_re X Y hX hY α hα μ hm'
  rw [hXY]
  refine ⟨μ, hm', fun z hz => hmax z (Multiset.mem_toFinset.mpr hz), ?_⟩
  have htrace : (X + Y).trace.re = A.trace := by
    rw [Matrix.trace_add, Complex.add_re]
    have hzero (i : Fin n) : S i i = 0 := by
      have he : S i i = -S i i := congrFun (congrFun hS i) i
      linarith
    simp [X, Y, complexify, Matrix.trace, hzero, Complex.re_sum]
  have hsum : (roots.map Complex.re).sum = A.trace := by
    rw [← htrace, Matrix.trace_eq_sum_roots_charpoly]
    exact (map_multiset_sum Complex.reAddGroupHom roots).symm
  have hmean : A.trace / (n : ℝ) ≤ μ.re := by
    have hb := Multiset.sum_le_card_nsmul (roots.map Complex.re) μ.re (by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hq
      exact hmax z (Multiset.mem_toFinset.mpr hz))
    rw [hsum, Multiset.card_map, hcard, nsmul_eq_mul] at hb
    exact (div_le_iff₀ (by exact_mod_cast hn)).mpr (by rwa [mul_comm])
  rw [abs_of_nonneg (sub_nonneg.mpr hμ)]
  linarith
