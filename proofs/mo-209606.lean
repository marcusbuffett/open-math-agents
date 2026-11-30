import OMAStatements.S_mo_209606
import Mathlib

open MeasureTheory OMA.S_mo_209606
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_209606.main := by
  intro S _ _ _ _ μ _ m p s hp hnorm _ B hB
  let c (i : Fin m) := fourierCoeff μ p (s i)
  let D := ∑ i, (c i)^2
  let K (x : S) := ∑ i, (s i x)^2
  let v (x : S) := ∑ i, c i * s i x
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs (x : S) : (v x)^2 ≤ D * K x := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsup (x : S) : v x ≤ Real.sqrt (D * B) :=
    Real.le_sqrt_of_sq_le ((hcs x).trans (mul_le_mul_of_nonneg_left (hB x) hD))
  have hcont : Continuous v := by unfold v; fun_prop
  have hint : (∫ x, p x * v x ∂μ) = D := by
    simp only [v, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      simp_rw [show ∀ x, p x * (c i * s i x) = c i * (p x * s i x) by intro x; ring,
        integral_const_mul]
      exact (pow_two (c i)).symm
    · intro i _
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hb : D ≤ Real.sqrt (D * B) := by
    calc
      _ = ∫ x, p x * v x ∂μ := hint.symm
      _ ≤ ∫ x, Real.sqrt (D * B) * p x ∂μ := by
        apply integral_mono
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
        · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
        · intro x
          simpa [mul_comm] using mul_le_mul_of_nonneg_left (hsup x) (hp x)
      _ = _ := by rw [integral_const_mul, hnorm, mul_one]
  have hB' : 0 ≤ B := by
    obtain ⟨x⟩ : Nonempty S := nonempty_of_isProbabilityMeasure μ
    exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i x)).trans (hB x)
  have hdB : D ≤ B := by
    have hsq := mul_self_le_mul_self hD hb
    have hsqrt := Real.sq_sqrt (mul_nonneg hD hB')
    by_contra! hh
    have hh' := mul_pos (hB'.trans_lt hh) (sub_pos.mpr hh)
    nlinarith
  exact ⟨hdB, fun x ↦ (hcs x).trans (mul_le_mul_of_nonneg_right hdB
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i x)))⟩
