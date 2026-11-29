import OMAStatements.S_arxiv_2611_25844

open OMA.S_arxiv_2611_25844
open scoped BigOperators InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  classical
  intro d n D _ _ _ _ μ _ _ E _ _ _ e _ Λ _ hdim K ω hω hK
  let a : Λ → E := fun i => (↑(Real.sqrt (ω i)) : ℂ) • K i
  have hweighted (i : Λ) (v : E) : ‖⟪a i, v⟫_ℂ‖ ^ 2 =
      ω i * ‖value i.val (e.symm v)‖ ^ 2 := by
    change ‖⟪(↑(Real.sqrt (ω i)) : ℂ) • K i, v⟫_ℂ‖ ^ 2 = _
    rw [inner_smul_left, hK, norm_mul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hω i).le]
  constructor
  · intro h
    let T : E →ₗ[ℂ] EuclideanSpace ℂ Λ :=
      (WithLp.linearEquiv 2 ℂ (Λ → ℂ)).symm.toLinearMap.comp
        (LinearMap.pi fun i => (innerSL ℂ (a i)).toLinearMap)
    have hT (v : E) (i : Λ) : T v i = ⟪a i, v⟫_ℂ := rfl
    have hnorm (v : E) : ‖T v‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hT, hweighted]
      simpa only [e.apply_symm_apply] using (h (e.symm v)).symm
    let TI : E →ₗᵢ[ℂ] EuclideanSpace ℂ Λ := ⟨T, hnorm⟩
    have hcard : Module.finrank ℂ E = Module.finrank ℂ (EuclideanSpace ℂ Λ) := by
      simpa [finrank_euclideanSpace] using hdim.symm
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp TI.injective
    let U : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ Λ :=
      ⟨LinearEquiv.ofBijective T ⟨TI.injective, hsurj⟩, hnorm⟩
    let b : OrthonormalBasis Λ ℂ E := ⟨U⟩
    have hb (i : Λ) : b i = a i := by
      apply ext_inner_right ℂ
      intro v
      rw [← b.repr_apply_apply]
      exact hT v i
    have hunit (i : Λ) : Real.sqrt (ω i) * ‖K i‖ = 1 := by
      have hu := b.orthonormal.norm_eq_one i
      rw [hb i] at hu
      simpa [a, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)] using hu
    have hcoef (i : Λ) : Real.sqrt (ω i) = ‖K i‖⁻¹ := by
      have hne : ‖K i‖ ≠ 0 := by
        intro hz
        have hi := hunit i
        simp [hz] at hi
      rw [← one_div]
      exact (eq_div_iff hne).2 (hunit i)
    refine ⟨fun i => ?_, b, fun i => ?_⟩
    · rw [← Real.sq_sqrt (hω i).le, hcoef i, inv_pow]
    · rw [hb i]
      unfold a
      rw [hcoef i]
  · rintro ⟨hw, b, hb⟩ p
    calc
      ‖e p‖ ^ 2 = ‖b.repr (e p)‖ ^ 2 := by rw [b.repr.norm_map]
      _ = ∑ i : Λ, ‖⟪b i, e p⟫_ℂ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [b.repr_apply_apply]
      _ = ∑ i : Λ, ω i * ‖value i.val p‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb i, inner_smul_left, hK, e.symm_apply_apply, norm_mul, Complex.conj_ofReal,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          mul_pow, inv_pow, hw i]
