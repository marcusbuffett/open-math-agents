import OMAStatements.S_mo_510062

open OMA.S_mo_510062
open scoped BigOperators

open MvPolynomial

private theorem rescale_inverse {K : Type*} [Field K] {n : ℕ} (W : Fin n → Kˣ)
    (f : MvPolynomial (Fin n) K) :
    rescale (fun i => (W i)⁻¹) (rescale W f) = f := by
  have h : (rescale (fun i => (W i)⁻¹)).comp (rescale W) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    have hX : rescale W (X i) = C (W i : K) * X i := aeval_X _ _
    rw [hX, map_mul]
    simp only [rescale, aeval_C, aeval_X]
    change C (W i : K) * (C ((↑((W i)⁻¹)) : K) * X i) = X i
    rw [← mul_assoc, ← C_mul]
    simp
  exact DFunLike.congr_fun h f

theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ n v s hs _ _ W _ I
  let incl : MvPolynomial (Fin n) v.valuationSubring →+* MvPolynomial (Fin n) K :=
    map v.valuationSubring.subtype
  let red : MvPolynomial (Fin n) v.valuationSubring →+*
      MvPolynomial (Fin n) (IsLocalRing.ResidueField v.valuationSubring) :=
    map (IsLocalRing.residue _)
  let back := (rescale (fun i => (W i)⁻¹)).toRingHom.comp incl
  let J := Ideal.comap back I
  have hred : Function.Surjective red := map_surjective _ IsLocalRing.residue_surjective
  have he : initialForms v s W I = (Ideal.map red J : Set _) := by
    ext p
    change (_ ∨ _) ↔ p ∈ Ideal.map red J
    rw [Ideal.mem_map_iff_of_surjective red hred]
    constructor
    · rintro (rfl | ⟨f, hf, c, F, _, hF, _, hp⟩)
      · exact ⟨0, J.zero_mem, map_zero red⟩
      · refine ⟨F, ?_, hp⟩
        change rescale (fun i => (W i)⁻¹) (map v.valuationSubring.subtype F) ∈ I
        rw [hF, map_mul, rescale_inverse]
        exact I.mul_mem_left _ hf
    · rintro ⟨F, hF, rfl⟩
      by_cases hzero : red F = 0
      · exact Or.inl hzero
      · right
        refine ⟨back F, hF, 1, F, by simpa using hs.symm, ?_, ?_, rfl⟩
        · change incl F = C (1 : K) * rescale W (rescale (fun i => (W i)⁻¹) (incl F))
          rw [C_1, one_mul]
          have h := rescale_inverse (fun i => (W i)⁻¹) (incl F)
          simpa only [inv_inv] using h.symm
        · by_contra h
          apply hzero
          ext m
          rw [coeff_zero]
          change coeff m (map (IsLocalRing.residue _) F) = 0
          rw [coeff_map, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
          exact lt_of_le_of_ne ((coeff m F).property) (fun hm => h ⟨m, hm⟩)
  rw [he, Ideal.span_eq]
