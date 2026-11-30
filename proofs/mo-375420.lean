import OMAStatements.S_mo_375420

open Metric Set Submodule
open scoped OnePoint InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_375420.main := by
  intro E _ _ _ v hv r hr e
  let pole : sphere (0 : E) 1 := ⟨v, by simpa using hv⟩
  have hinf : e ∞ = pole := OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty ..
  have hcoe (w : (ℝ ∙ v)ᗮ) : e w = stereoInvFun hv w :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe ..
  have hrad : 0 < Real.sqrt (r ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp [hinf, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hrad.le]
  | coe w =>
    have hwv : ⟪(w : E), v⟫_ℝ = 0 :=
      (inner_eq_zero_symm.mp (w.property v (mem_span_singleton_self v)))
    have hin (y : E) (hy : y ∈ sphere (0 : E) 1) : ‖y‖ = 1 := by
      simpa using hy
    have hinner : ⟪(stereoInvFun hv w : E), v⟫_ℝ =
        (‖(w : E)‖ ^ 2 - 4) / (‖(w : E)‖ ^ 2 + 4) := by
      rw [stereoInvFun_apply]
      simp [inner_smul_left, inner_add_left, hwv, hv, div_eq_mul_inv,
        mul_comm]
    have hdist : dist (stereoInvFun hv w) pole ^ 2 = 16 / (‖(w : E)‖ ^ 2 + 4) := by
      change dist (stereoInvFun hv w : E) v ^ 2 = _
      rw [dist_eq_norm, norm_sub_sq_real,
        hin _ (stereoInvFun hv w).property, hv, hinner]
      have h : ‖(w : E)‖ ^ 2 + 4 ≠ 0 := by positivity
      field_simp
      ring
    simp only [mem_preimage, mem_closedBall, hinf, hcoe, mem_insert_iff, OnePoint.coe_ne_infty,
      false_or, mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_compl_iff, mem_ball,
      dist_zero_right, not_lt]
    constructor
    · intro hd
      have hs : dist (stereoInvFun hv w) pole ^ 2 ≤
          (4 / Real.sqrt (r ^ 2 + 4)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hd 2
      rw [hdist, div_pow, Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + 4)] at hs
      have hle : r ^ 2 + 4 ≤ ‖(w : E)‖ ^ 2 + 4 :=
        (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 16)
          (by positivity) (by positivity)).mp (by norm_num at hs ⊢; exact hs)
      change r ≤ ‖(w : E)‖
      nlinarith [norm_nonneg (w : E)]
    · intro hw
      have hle : r ^ 2 + 4 ≤ ‖(w : E)‖ ^ 2 + 4 := by
        change r ≤ ‖(w : E)‖ at hw
        gcongr
      have hs : dist (stereoInvFun hv w) pole ^ 2 ≤
          (4 / Real.sqrt (r ^ 2 + 4)) ^ 2 := by
        rw [hdist, div_pow, Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + 4)]
        norm_num
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
      nlinarith [dist_nonneg (x := stereoInvFun hv w) (y := pole),
        show 0 ≤ 4 / Real.sqrt (r ^ 2 + 4) by positivity]
