import OMAStatements.S_mo_376074

open OMA.S_mo_376074
open scoped BigOperators

open MeasureTheory
open scoped unitInterval

private theorem integral_monomial (m : ℕ) :
    (∫ t : I, (t : ℝ) ^ m) = 1 / ((m : ℝ) + 1) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x : ℝ => x ^ m)]
  change (∫ x in Set.Icc (0 : ℝ) 1, x ^ m) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have h : m + 1 ≠ 0 := Nat.succ_ne_zero m
  simp [zero_pow h]

theorem OMA.solution : type_of% @OMA.S_mo_376074.main := by
  classical
  intro n k
  have h : Measurable (fun x : Fin n → I => ∑ i, (x i : ℝ) ^ 2) := by fun_prop
  rw [squaredRadiusLaw, integral_map h.aemeasurable]
  · simp_rw [Finset.sum_pow_eq_sum_piAntidiag]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro a _
      rw [integral_const_mul]
      simp_rw [← pow_mul]
      rw [integral_fintype_prod_volume_eq_prod (fun i (t : I) => (t : ℝ) ^ (2 * a i))]
      simp [integral_monomial, Nat.cast_mul]
    · intro a _
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact HasCompactSupport.of_compactSpace _
  · exact (continuous_id.pow k).aestronglyMeasurable
