import OMAStatements.S_mo_179991

open OMA.S_mo_179991
open scoped BigOperators

open Real

private theorem grouping (q x y : ℝ) (hx : x < 1) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have hp : 0 < 1 - x := by linarith
  have hq : (1 - x) ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp q)
  have hr : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp
  rw [powerSum, powerSum, hr, Real.div_rpow hy hp.le,
    Real.div_rpow (by linarith : 0 ≤ 1 - x - y) hp.le]
  field_simp
  ring

private theorem powerSum_pos (q x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < powerSum q x := by
  unfold powerSum
  by_cases hx0 : x = 0
  · have h := Real.rpow_nonneg hx q
    rw [hx0, sub_zero, Real.one_rpow] at *
    linarith
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hx0)) q)
      (Real.rpow_nonneg (by linarith) q)

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp
    ring
  · intro x hx hx'
    have hx₁ : 0 < 1 - x := by linarith
    have mul_power (p : ℝ) (hp : 0 < p) : p * p ^ (q - 1) = p ^ q := by
      calc
        p * p ^ (q - 1) = p ^ (1 : ℝ) * p ^ (q - 1) := by rw [Real.rpow_one]
        _ = p ^ q := by rw [← Real.rpow_add hp, show 1 + (q - 1) = q by ring]
    unfold tsallis powerSum qInformation
    field_simp
    linear_combination (mul_power x hx).symm + (mul_power (1 - x) hx₁).symm
  · intro x y hx hx' hy hy' hxy _
    have heq : x ^ q + y ^ q + (1 - x - y) ^ q =
        y ^ q + x ^ q + (1 - y - x) ^ q := by
      rw [add_comm (x ^ q), show 1 - x - y = 1 - y - x by ring]
    have hg := (grouping q x y hx' hy hxy).trans
      (heq.trans (grouping q y x hy' hx (by linarith)).symm)
    constructor
    · unfold tsallis
      field_simp
      linarith only [hg]
    · have hexp (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
          Real.exp ((1 - q) * renyi q p) = powerSum q p := by
        unfold renyi
        rw [mul_div_cancel₀ _ hden, Real.exp_log (powerSum_pos q p hp hp')]
      rw [hexp x hx hx'.le, hexp y hy hy'.le,
        hexp _ (div_nonneg hy (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith)),
        hexp _ (div_nonneg hx (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith))]
      exact hg
