import OMAStatements.S_mo_68706
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  constructor
  · intro R S _ _ _ _ x hx
    simpa only [Polynomial.ringKrullDim_of_isNoetherianRing] using
      ringKrullDim_le_of_surjective (aeval (R := R) x).toRingHom hx
  · intro R _ _ _
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    let K := FractionRing R
    let a := algebraMap R K
    let x := (a π)⁻¹
    have ha : Function.Injective a := IsFractionRing.injective R K
    have hπK : a π ≠ 0 := fun h => hπ.ne_zero (ha (h.trans a.map_zero.symm))
    refine ⟨x, ha, ?_, ?_, ?_, ringKrullDim_eq_zero_of_field K,
      IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · intro z
      obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hc) hπ
      refine ⟨C (b * (↑v⁻¹ : R)) * X ^ n, ?_⟩
      have hv : a (↑v⁻¹ : R) = (a (↑v : R))⁻¹ := by
        exact Units.val_inv_eq_inv_val (v.map a.toMonoidHom)
      simp only [map_mul, aeval_C, map_pow, aeval_X]
      change a b * a (↑v⁻¹ : R) * x ^ n = a b / (a (↑v : R) * a π ^ n)
      rw [hv, div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring
    · refine ⟨C π * X - 1, ?_, ?_⟩
      · intro h
        have := congrArg constantCoeff h
        simp at this
      · simp only [map_sub, map_mul, aeval_C, aeval_X, map_one]
        change a π * (a π)⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ hπK, sub_self]
    · intro h
      obtain ⟨v, hv⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R)).mp h
      have hm : π * v = 1 := ha (by
        rw [map_mul, hv, map_one]
        exact mul_inv_cancel₀ hπK)
      exact hπ.not_isUnit (isUnit_of_dvd_one ⟨v, hm.symm⟩)
