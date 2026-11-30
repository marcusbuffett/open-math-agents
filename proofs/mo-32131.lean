import OMAStatements.S_mo_32131
import Mathlib

open MvPowerSeries OMA.S_mo_32131

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  let p : Prime := ⟨2, Nat.prime_two⟩
  let d := pderiv ℚ p
  have h1 : constantCoeff (d zeta) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [d, coeff_pderiv, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
    rfl
  have hu : IsUnit (d zeta) := isUnit_iff_constantCoeff.mpr (by rw [h1]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hu
  let D : Derivation ℚ Series Series := (↑u⁻¹ : Series) • d
  have hD : D zeta = 1 := by
    simp only [D, Derivation.smul_apply, smul_eq_mul, ← hu, Units.inv_mul]
  have hz : constantCoeff zeta = 1 := rfl
  have hs : PowerSeries.HasSubst (zeta - 1) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    simp [hz]
  let E : PowerSeries ℚ →ₐ[ℚ] Series := PowerSeries.substAlgHom hs
  let f := E (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  have hf : f ^ 2 = zeta := by
    have hbin : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + PowerSeries.X := by
      rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
        PowerSeries.binomialSeries_nat, pow_one]
    dsimp only [f]
    rw [← map_pow, hbin, map_add, map_one]
    have hX : E PowerSeries.X = zeta - 1 := by
      simpa only [E, PowerSeries.coe_substAlgHom] using PowerSeries.subst_X hs
    rw [hX]
    ring
  have hf0 : constantCoeff f = 1 := by
    simp only [f, E, PowerSeries.coe_substAlgHom]
    rw [PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
    · simp
    · intro k hk
      simp [map_pow, hz, zero_pow hk]
  refine ⟨D, f, fun k ↦ ?_, hf0, hf, ?_⟩
  · rw [D.leibniz_pow, hD]
    simp [smul_eq_mul, nsmul_eq_mul]
  · calc
      2 * f * D f = D (f ^ 2) := by
        rw [sq, D.leibniz]
        simp only [smul_eq_mul]
        ring
      _ = 1 := hf ▸ hD
