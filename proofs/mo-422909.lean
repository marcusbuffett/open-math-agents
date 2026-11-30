import OMAStatements.S_mo_422909

open OMA.S_mo_422909
open scoped BigOperators

open Matrix Unitary
open scoped BigOperators

private theorem weightedRows_det_zero {n : ℕ} {B : Matrix (Fin n × Fin n) (Fin n) ℂ}
    (hB : ∀ r : Fin n → Fin n × Fin n, (Matrix.of fun i j => B (r i) j).det = 0)
    (c : Fin n → Fin n × Fin n → ℂ) :
    (Matrix.of fun i j => ∑ p : Fin n × Fin n, c i p * B p j).det = 0 := by
  classical
  let M : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ := detRowAlternating
  have hrows : (Matrix.of fun i j => ∑ p : Fin n × Fin n, c i p * B p j) =
      (fun i => ∑ p : Fin n × Fin n, c i p • B p) := by
    ext i j
    simp
  rw [hrows]
  change M.toMultilinearMap _ = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  change M (fun i => c i (r i) • B (r i)) = 0
  rw [AlternatingMap.map_smul_univ]
  have hz : M (fun i => B (r i)) = 0 := hB r
  rw [hz, smul_zero]

private theorem conjugate_minors {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (U V : Matrix (Fin n) (Fin n) ℂ) (hpow : ∀ j : ℕ, B ^ j = U * A ^ j * V)
    (hA : ∀ r, powerMinor A r = 0) : ∀ r, powerMinor B r = 0 := by
  intro r
  have hs (i j : Fin n) :
      (B ^ j.val) (r i).1 (r i).2 =
        ∑ p : Fin n × Fin n, (U (r i).1 p.1 * V p.2 (r i).2) * (A ^ j.val) p.1 p.2 := by
    rw [hpow]
    simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    congr 1
    funext a
    congr 1
    funext b
    ring
  simp only [powerMinor, hs]
  exact weightedRows_det_zero (B := Matrix.of fun p j => (A ^ j.val) p.1 p.2) hA _

private theorem diagonal_minors {n : ℕ} (v : Fin n → ℂ) :
    (∀ r, powerMinor (Matrix.diagonal v) r = 0) ↔ (Matrix.vandermonde v).det = 0 := by
  constructor
  · intro h
    simpa [powerMinor, Matrix.diagonal_pow, Matrix.vandermonde] using h (fun i => (i, i))
  · intro hv r
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k =>
      if (r i).1 = k ∧ (r i).2 = k then 1 else 0
    have heq : (Matrix.of fun (i j : Fin n) => ((Matrix.diagonal v) ^ j.val) (r i).1 (r i).2) =
        C * Matrix.vandermonde v := by
      ext i j
      simp only [Matrix.of_apply]
      rw [Matrix.mul_apply, Matrix.diagonal_pow]
      simp only [C, Matrix.of_apply, Matrix.vandermonde, ite_mul, one_mul, zero_mul,
        Matrix.diagonal_apply]
      split_ifs with h
      · simp [h]
      · symm
        apply Finset.sum_eq_zero
        intro k _
        simp only [ite_eq_right_iff]
        exact fun hk => (h (hk.1.trans hk.2.symm)).elim
    change (Matrix.of _).det = 0
    rw [heq, Matrix.det_mul, hv, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_422909.main := by
  have key (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
      (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
        ∀ r, powerMinor A r = 0 := by
    let v : Fin n → ℂ := fun i => (hA.eigenvalues i : ℂ)
    let U := hA.eigenvectorUnitary
    have hf (j : ℕ) : (Matrix.diagonal v) ^ j = (star U : Matrix (Fin n) (Fin n) ℂ) * A ^ j * (U : Matrix (Fin n) (Fin n) ℂ) := by
      have hd : conjStarAlgAut ℂ _ (star U) A = Matrix.diagonal v :=
        hA.conjStarAlgAut_star_eigenvectorUnitary
      rw [← hd, ← map_pow]
      simp only [conjStarAlgAut_star_apply]
    have hg (j : ℕ) : A ^ j = (U : Matrix (Fin n) (Fin n) ℂ) * (Matrix.diagonal v) ^ j * (star U : Matrix (Fin n) (Fin n) ℂ) := by
      calc
        A ^ j = (conjStarAlgAut ℂ _ U (Matrix.diagonal v)) ^ j :=
          congrArg (fun M : Matrix _ _ ℂ => M ^ j) hA.spectral_theorem
        _ = conjStarAlgAut ℂ _ U ((Matrix.diagonal v) ^ j) := (map_pow _ _ _).symm
        _ = _ := conjStarAlgAut_apply _ _
    have hconj : (∀ r, powerMinor A r = 0) ↔ ∀ r, powerMinor (Matrix.diagonal v) r = 0 :=
      ⟨conjugate_minors _ _ hf, conjugate_minors _ _ hg⟩
    rw [hconj, diagonal_minors, Matrix.det_vandermonde_eq_zero_iff]
    simp [v]
  refine ⟨key, fun n => ?_⟩
  congr 1
  ext p
  exact ⟨fun ⟨h, hp⟩ => ⟨h, (key n _ h).mp hp⟩,
    fun ⟨h, hp⟩ => ⟨h, (key n _ h).mpr hp⟩⟩
