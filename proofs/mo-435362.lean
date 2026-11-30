import OMAStatements.S_mo_435362
import Mathlib

open OMA.S_mo_435362

open Real

theorem OMA.solution : type_of% @OMA.S_mo_435362.main := by
  constructor
  · intro h
    simp [printedProfile, unconstrainedProfile, arctan_one] at h
    linarith [Real.pi_gt_three]
  · intro θ hθ
    rcases hθ.1.eq_or_lt with h₀ | hpos
    · subst θ
      simp [correctedProfile, unconstrainedProfile]
    rcases hθ.2.eq_or_lt with hπ | hlt
    · subst θ
      simp [correctedProfile, unconstrainedProfile, Real.pi_ne_zero]
      <;> field_simp [Real.pi_ne_zero]
      <;> ring
    let t := θ / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < π / 2 := by dsimp [t]; linarith
    have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht1⟩
    have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
    have hθt : θ = 2 * t := by dsimp [t]; ring
    have hs : sin θ = 2 * sin t * cos t := by rw [hθt, sin_two_mul]
    have hc : cos θ = cos t ^ 2 - sin t ^ 2 := by
      rw [hθt, cos_two_mul]
      nlinarith [sin_sq_add_cos_sq t]
    have han : 1 + cos θ = 2 * cos t ^ 2 := by
      rw [hc]
      nlinarith [sin_sq_add_cos_sq t]
    have hsn : 1 - cos θ = 2 * sin t ^ 2 := by
      rw [hc]
      nlinarith [sin_sq_add_cos_sq t]
    have hright : sin θ / (1 + cos θ) = tan t := by
      rw [hs, han, tan_eq_sin_div_cos]
      field_simp [hcos.ne']
    have hleft : sin θ / (1 - cos θ) = tan (π / 2 - t) := by
      rw [hs, hsn, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div]
      field_simp [hsin.ne']
    unfold correctedProfile unconstrainedProfile
    rw [hright, hleft, arctan_tan (by linarith [Real.pi_pos]) (by linarith),
      arctan_tan (by linarith [Real.pi_pos]) ht1]
    dsimp [t]
    field_simp [Real.pi_ne_zero]
    <;> ring
