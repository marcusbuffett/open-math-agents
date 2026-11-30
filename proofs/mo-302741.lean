import OMAStatements.S_mo_302741

open OMA.S_mo_302741
open scoped BigOperators

open Matrix Complex
open scoped ComplexConjugate

private theorem norm_det_eq_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) : ‖U.det‖ = 1 := by
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  change conj U.det * U.det = 1 at h
  rw [Complex.conj_mul'] at h
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp
  rw [one_pow]
  exact_mod_cast h

private theorem norm_eq_one_of_pow {z : ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : ‖z ^ n‖ = 1) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
  simpa [norm_pow] using h

private theorem unitary_smul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (z • U)ᴴ * (z • U) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hU, smul_smul]
  change (conj z * z) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
  rw [Complex.conj_mul', hz]
  simp

private theorem smul_congruence {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (z • U) * A * (z • U)ᵀ = z ^ 2 • (U * A * Uᵀ) := by
  rw [Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hD⟩ ζ hζ
    have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow hk.ne' (by rw [hζ, norm_one])
    have hUn := norm_det_eq_one hU
    have hdet : U.det ≠ 0 := by
      intro h
      simp [h] at hUn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have hzn : ‖z‖ = 1 := norm_eq_one_of_pow hn.ne' (by rw [hz, norm_div, hζn, hUn, div_one])
    let W := z • U
    have hWd : W.det = ζ := by
      rw [Matrix.det_smul, Fintype.card_fin, hz, div_mul_cancel₀ _ hdet]
    have hD' : W * A * Wᵀ = z ^ 2 • diagonal (fun i => (d i : ℂ)) := by
      rw [smul_congruence, hD]
    refine ⟨W, d, z ^ 2, unitary_smul hU hzn, hWd, hd, by simp [norm_pow, hzn], hD', ?_⟩
    have h := congrArg Matrix.det hD'
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hWd] at h
    rw [← h]
    ring
  · intro h
    obtain ⟨W, d, phase, hW, _, hd, hp, hD, _⟩ := h 1 (one_pow k)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (phase⁻¹) (by decide : 0 < 2)
    have hzn : ‖z‖ = 1 :=
      norm_eq_one_of_pow (by decide : (2 : ℕ) ≠ 0) (by rw [hz, norm_inv, hp, inv_one])
    have hp0 : phase ≠ 0 := by
      intro h
      simp [h] at hp
    refine ⟨z • W, d, unitary_smul hW hzn, hd, ?_⟩
    rw [smul_congruence, hD, smul_smul, hz, inv_mul_cancel₀ hp0, one_smul]
