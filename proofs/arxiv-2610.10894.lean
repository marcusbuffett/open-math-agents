import OMAStatements.S_arxiv_2610_10894

open Matrix OMA.S_arxiv_2610_10894

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  have hr : r ^ 2 = 3 := by
    unfold r
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI := Complex.I_sq
  have hstar : star r = r := by simp [r]
  have ha : alpha = -1 / 2 - r * Complex.I / 6 := by
    have hprod : (-1 / 2 - r * Complex.I / 6) * (z - 1) = 1 := calc
      _ = (9 - r ^ 2 * Complex.I ^ 2) / 12 := by unfold z; ring
      _ = _ := by rw [hr, hI]; norm_num
    have hne : z - 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod
      exact zero_ne_one hprod
    exact (div_eq_iff hne).2 hprod.symm
  have hb : beta = r * (-1 + Complex.I) / 3 := by
    have hz : z * (z - 1) = -r * Complex.I := calc
      _ = (3 + r ^ 2 * Complex.I ^ 2) / 4 - r * Complex.I := by unfold z; ring
      _ = _ := by rw [hr, hI]; ring
    have hprod : r * (-1 + Complex.I) / 3 * (z * (z - 1)) = 1 + Complex.I := calc
      _ = (r ^ 2 / 3) * (Complex.I - Complex.I ^ 2) := by rw [hz]; ring
      _ = _ := by rw [hr, hI]; ring
    have hne : z * (z - 1) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod
      have h := congrArg Complex.re hprod
      norm_num at h
    exact (div_eq_iff hne).2 hprod.symm
  have ha' : star alpha = -1 / 2 + r * Complex.I / 6 := by
    rw [ha]
    simp [star_sub, star_mul, hstar, Complex.conj_I]
    ring
  have hb' : star beta = r * (-1 - Complex.I) / 3 := by
    rw [hb]
    simp [star_mul, hstar, Complex.conj_I, sub_eq_add_neg, mul_comm]
  have haa : alpha * star alpha = 1 / 3 := by
    rw [ha', ha]
    calc
      _ = (9 - r ^ 2 * Complex.I ^ 2) / 36 := by ring
      _ = _ := by rw [hr, hI]; norm_num
  have hbb : beta * star beta = 2 / 3 := by
    rw [hb', hb]
    calc
      _ = (r ^ 2 / 9) * (1 - Complex.I ^ 2) := by ring
      _ = _ := by rw [hr, hI]; norm_num
  have ha2 : alpha ^ 2 = 1 / 6 + r * Complex.I / 6 := calc
    _ = (9 + r ^ 2 * Complex.I ^ 2) / 36 + r * Complex.I / 6 := by rw [ha]; ring
    _ = _ := by rw [hr, hI]; ring
  have ha2' : (star alpha) ^ 2 = 1 / 6 - r * Complex.I / 6 := calc
    _ = (9 + r ^ 2 * Complex.I ^ 2) / 36 - r * Complex.I / 6 := by rw [ha']; ring
    _ = _ := by rw [hr, hI]; ring
  have hcross : alpha ^ 2 * star beta + (star alpha) ^ 2 * beta = (3 - r) / 9 := by
    rw [ha2, ha2', hb', hb]
    calc
      _ = (-r - r ^ 2 * Complex.I ^ 2) / 9 := by ring
      _ = _ := by rw [hr, hI]; ring
  have hindex : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have hdet : h29.det = -(2 + r) / 9 := calc
    _ = 1 - 3 * (alpha * star alpha) - beta * star beta + (alpha * star alpha) ^ 2 +
        (alpha ^ 2 * star beta + (star alpha) ^ 2 * beta) := by
      unfold h29
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, hindex]
      ring
    _ = _ := by rw [haa, hbb, hcross]; ring
  have hJ : signature.det = -1 := by
    simp [signature, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hζ : star zeta12 = (r - Complex.I) / 2 := by
    simp [zeta12, hstar, Complex.conj_I, sub_eq_add_neg]
  refine ⟨hdet, by rw [hdet, hJ]; ring, ?_⟩
  change (2 + r) / 9 = ((1 + zeta12) / 3) * (starRingEnd ℂ) ((1 + zeta12) / 3)
  simp only [map_div₀, map_add, map_one, map_ofNat]
  change (2 + r) / 9 = ((1 + zeta12) / 3) * ((1 + star zeta12) / 3)
  rw [hζ]
  calc
    _ = ((2 + r) ^ 2 - Complex.I ^ 2) / 36 := by
      have h := hr
      linear_combination -h / 36 + (hI : Complex.I ^ 2 = -1) / 36
    _ = _ := by unfold zeta12; ring
