import OMAStatements.S_mo_378716
import Mathlib

open scoped InnerProductSpace
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro E _ _ L Λ d dStar D DStar η hL hd hD hcomm hK hη hη' hcurv
  have hstart : d (Λ η) = I • DStar η := by
    have hh := hK η
    rw [hη, map_zero, zero_sub, neg_smul, neg_inj] at hh
    exact hh
  have hpair : ⟪Λ η, Λ η⟫_ℂ =
      -((2 * (Real.pi : ℂ))⁻¹ * ⟪DStar η, DStar η⟫_ℂ) := by
    rw [← hL, hcurv, inner_smul_right, inner_add_right, hstart, map_smul,
      inner_smul_right, hD, hd, hη', inner_zero_left, add_zero]
    calc
      I / (2 * (Real.pi : ℂ)) * (I * ⟪DStar η, DStar η⟫_ℂ) =
          (I * I) * ((2 * (Real.pi : ℂ))⁻¹ * ⟪DStar η, DStar η⟫_ℂ) := by
            rw [div_eq_mul_inv]
            ring
      _ = _ := by rw [I_mul_I, neg_one_mul]
  have hre := congrArg Complex.re hpair
  have hp : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have he : ‖Λ η‖ ^ 2 = -((2 * Real.pi)⁻¹ * ‖DStar η‖ ^ 2) := by
    simpa [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
      inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  have hzero : Λ η = 0 := by
    apply norm_eq_zero.mp
    nlinarith [mul_nonneg hp.le (sq_nonneg ‖DStar η‖)]
  have hzero' : DStar η = 0 := by
    apply norm_eq_zero.mp
    simpa [hzero, hp.ne'] using he.symm
  refine ⟨hzero, hzero', ?_⟩
  have hL' (x y : E) : ⟪L x, y⟫_ℂ = ⟪x, Λ y⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (hL y x)
  have hD' (x y : E) : ⟪x, DStar y⟫_ℂ = ⟪D x, y⟫_ℂ := by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (hD y x)).symm
  have hstar (x : E) : dStar (L x) - L (dStar x) = I • D x := by
    apply ext_inner_right ℂ
    intro y
    rw [inner_sub_left, ← hd, hL', hL', ← hd, ← inner_sub_right, hK,
      inner_smul_right, hD', inner_smul_left, conj_I]
  have h1 := hstar η
  rw [hη', map_zero, sub_zero] at h1
  simp [hcomm, hη, h1]
