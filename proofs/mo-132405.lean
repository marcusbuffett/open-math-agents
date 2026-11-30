import OMAStatements.S_mo_132405

open OMA.S_mo_132405 Matrix BigOperators

private theorem diagonalEpigraph {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (a : Fin (Fintype.card ι) → ℝ)
    (ha : Antitone a) (k : ℕ) (hk : k ≤ Fintype.card ι) (z : ℝ) :
    (∑ i : Fin k, a (Fin.castLE hk i)) ≤ z ↔
      ∃ (t : ℝ) (Z : Matrix ι ι ℝ), Z.PosSemidef ∧
        (Z - (diagonal (a ∘ e.symm) - t • 1)).PosSemidef ∧
        (k : ℝ) * t + Z.trace ≤ z := by
  let f := (Fin.castLEEmb hk).trans e.toEmbedding
  let S := Finset.univ.map f
  have hcard : S.card = k := by simp [S]
  have hmem (i : ι) : i ∈ S ↔ (e.symm i).val < k := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      simp [f]
    · intro hi
      refine ⟨⟨(e.symm i).val, hi⟩, ?_⟩
      change e (Fin.castLE hk ⟨(e.symm i).val, hi⟩) = i
      rw [show Fin.castLE hk ⟨(e.symm i).val, hi⟩ = e.symm i from Fin.ext rfl,
        e.apply_symm_apply]
  have hsum : ∑ i ∈ S, a (e.symm i) = ∑ j : Fin k, a (Fin.castLE hk j) := by
    simp [S, f]
  constructor
  · intro h
    let t : ℝ := if hn : 0 < Fintype.card ι then
      a ⟨min k (Fintype.card ι - 1), by omega⟩ else 0
    have ht (i : ι) : (i ∈ S → t ≤ a (e.symm i)) ∧
        (i ∉ S → a (e.symm i) ≤ t) := by
      have hi := (e.symm i).isLt
      have hn : 0 < Fintype.card ι := by omega
      simp only [t, dif_pos hn]
      constructor
      · intro hs
        have hm := (hmem i).mp hs
        exact ha (show (e.symm i).val ≤ min k (Fintype.card ι - 1) by omega)
      · intro hs
        have hm := mt (hmem i).mpr hs
        exact ha (show min k (Fintype.card ι - 1) ≤ (e.symm i).val by omega)
    let d (i : ι) := max 0 (a (e.symm i) - t)
    refine ⟨t, diagonal d, .diagonal (fun i => le_max_left _ _), ?_, ?_⟩
    · rw [smul_one_eq_diagonal, diagonal_sub, diagonal_sub]
      exact .diagonal (fun i => sub_nonneg.mpr (le_max_right _ _))
    · have htr : (diagonal d).trace = ∑ i ∈ S, (a (e.symm i) - t) := by
        simp only [trace, diag_apply, diagonal_apply_eq]
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun i => i ∈ S) d]
        have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by
          ext i
          simp
        rw [hfilter]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => i ∉ S)) (f := d)
          (fun i hi => max_eq_left (sub_nonpos.mpr ((ht i).2 (Finset.mem_filter.mp hi).2))),
          add_zero]
        exact Finset.sum_congr rfl fun i hi => max_eq_right (sub_nonneg.mpr ((ht i).1 hi))
      rw [htr, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hsum]
      linarith
  · rintro ⟨t, Z, hZ, hdiff, hz⟩
    have hbound : ∑ i ∈ S, (a (e.symm i) - t) ≤ Z.trace := by
      calc
        _ ≤ ∑ i ∈ S, Z i i := Finset.sum_le_sum fun i _ => by
          have hi : 0 ≤ (Z - (diagonal (a ∘ e.symm) - t • 1)) i i := hdiff.diag_nonneg
          rw [smul_one_eq_diagonal] at hi
          simpa [sub_nonneg] using hi
        _ ≤ Z.trace :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hZ.diag_nonneg)
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hsum] at hbound
    linarith

private theorem epigraph {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card ι) (z : ℝ) :
    topSum hM hk ≤ z ↔ ∃ t Z, feasible M k z t Z := by
  unfold feasible
  let u := hM.eigenvectorUnitary
  let U : Matrix ι ι ℝ := u
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hleft : Uᴴ * U = 1 := Unitary.coe_star_mul_self u
  have hright : U * Uᴴ = 1 := Unitary.coe_mul_star_self u
  have hdiag : Uᴴ * M * U = diagonal (hM.eigenvalues₀ ∘ e.symm) := by
    have he := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at he
    exact he
  have hmat : U * diagonal (hM.eigenvalues₀ ∘ e.symm) * Uᴴ = M := by
    rw [← hdiag, ← mul_assoc U (Uᴴ * M) U, ← mul_assoc U Uᴴ M, hright, one_mul,
      mul_assoc M U Uᴴ, hright, mul_one]
  rw [topSum, diagonalEpigraph e _ hM.eigenvalues₀_antitone k hk z]
  constructor
  · rintro ⟨t, Z, hZ, hdiff, hz⟩
    refine ⟨t, U * Z * Uᴴ, hZ.mul_mul_conjTranspose_same U, ?_, ?_⟩
    · have he := hdiff.mul_mul_conjTranspose_same U
      rw [mul_sub, sub_mul, mul_sub, sub_mul, hmat, Matrix.mul_smul, smul_mul_assoc,
        mul_one, hright] at he
      exact he
    · rwa [trace_mul_cycle, hleft, one_mul]
  · rintro ⟨t, Z, hZ, hdiff, hz⟩
    refine ⟨t, Uᴴ * Z * U, hZ.conjTranspose_mul_mul_same U, ?_, ?_⟩
    · have he := hdiff.conjTranspose_mul_mul_same U
      rw [mul_sub, sub_mul, mul_sub, sub_mul, hdiag, Matrix.mul_smul, smul_mul_assoc,
        mul_one, hleft] at he
      exact he
    · rwa [trace_mul_cycle, hright, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_132405.main := by
  intro ι α _ _ _ G k hk z
  have h (a : α) : graphObjective (G a) hk ≤ z ↔
      ∃ t Z, feasible (laplacian (G a)) k z t Z := by
    classical
    exact epigraph _ ((G a).isHermitian_lapMatrix ℝ) k hk z
  constructor
  · constructor
    · intro hall
      choose t Z hc using fun a => (h a).mp (hall a)
      exact ⟨t, Z, hc⟩
    · rintro ⟨t, Z, hc⟩ a
      exact (h a).mpr ⟨t a, Z a, hc a⟩
  · constructor
    · rintro ⟨a, ha⟩
      obtain ⟨t, Z, hc⟩ := (h a).mp ha
      exact ⟨a, t, Z, hc⟩
    · rintro ⟨a, t, Z, hc⟩
      exact ⟨a, (h a).mpr ⟨t, Z, hc⟩⟩
