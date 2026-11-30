import OMAStatements.S_mo_370501

open OMA.S_mo_370501 PowerSeries
open scoped PowerSeries BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  let H : ℝ⟦X⟧ := 1 + X ^ 2 * tail γ
  let P := reciprocalExpansion γ
  have hH : H.constantCoeff = 1 := by simp [H]
  have hP0 : P.constantCoeff = 0 := by simp [P, reciprocalExpansion]
  have hP1 : P.coeff 1 = 1 := by
    change coeff 1 (X * H⁻¹) = 1
    rw [coeff_one_mul]
    simp [hH]
  let : Invertible (P.coeff 1) := hP1 ▸ invertibleOne
  have hInv : ⅟(P.coeff 1) = 1 := by
    rw [invOf_eq_inv, hP1, inv_one]
  let Q := P.substInv
  have hQR : P.subst Q = X := P.subst_substInv_right hP0
  have hQL : Q.subst P = X := P.subst_substInv_left hP0
  have hQ0 : Q.coeff 0 = 0 := by simp [Q, coeff_zero_eq_constantCoeff]
  have hQ1 : Q.coeff 1 = 1 := by
    change P.substInv.coeff 1 = 1
    rw [coeff_one_substInv, hInv]
  have hrec (n : ℕ) : Q.coeff (n + 2) =
      -PowerSeries.coeff (n + 2) (P.subst (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by
    simp only [Q, substInv, coeff_mk]
    rw [substInvFun.eq_3 P (n + 1) (by omega), hInv, neg_one_mul]
  have hH1 : H.coeff 1 = 0 := by
    dsimp [H]
    rw [map_add, coeff_X_pow_mul']
    norm_num
  have hP2 : P.coeff 2 = 0 := by
    have he : H⁻¹ * H = 1 := by rw [mul_comm]; exact PowerSeries.mul_inv_cancel H (hH ▸ one_ne_zero)
    have hm := congrArg (coeff 1) he
    rw [coeff_one_mul, hH, hH1] at hm
    simp at hm
    change coeff 2 (X * H⁻¹) = 0
    simpa only [pow_one] using
      (coeff_X_pow_mul (H⁻¹) 1 1).trans hm
  have hQ2 : Q.coeff 2 = 0 := by
    rw [hrec 0]
    have hsum : (∑ i : Fin (0 + 2), C (Q.coeff i.val) * X ^ i.val) = X := by
      rw [Fin.sum_univ_two]
      simp [hQ0, hQ1]
    simp [hsum, hP2]
  exact ⟨Q, hQR, hQL, hQ0, hQ1, hQ2, hrec⟩
