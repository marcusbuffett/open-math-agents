import OMAStatements.S_mo_433288

open Set Complex OMA.S_mo_433288
open scoped InnerProductSpace

private noncomputable def q {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (x : E) : ℂ := inner ℂ x (A x)

private theorem q_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (c : ℂ) (x : E) : q A (c • x) = (normSq c : ℂ) * q A x := by
  simp only [q, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc]
  rw [mul_conj]

private theorem q_add_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (x y : E) (c : ℂ) :
    q A (x + c • y) = q A x + (c * inner ℂ x (A y) + star c * inner ℂ y (A x)) +
      (normSq c : ℂ) * q A y := by
  unfold q
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← q, ← q, q_smul,
    map_smul, inner_smul_right, inner_smul_left]
  rw [Complex.star_def]
  unfold q
  ring

private theorem q_zero_between {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (x y : E) (hxp : 0 < (q A x).re) (hyn : (q A y).re < 0)
    (hxi : (q A x).im = 0) (hyi : (q A y).im = 0) :
    ∃ w : E, ‖w‖ = 1 ∧ q A w = 0 := by
  let a := inner ℂ x (A y)
  let b := inner ℂ y (A x)
  let l := a.im + b.im
  let m := a.re - b.re
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ (c * a + star c * b).im = 0 := by
    by_cases h : m = 0 ∧ l = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      simpa [l] using h.2
    · refine ⟨⟨m, -l⟩, ?_, ?_⟩
      · intro hz
        apply h
        exact ⟨congrArg re hz, neg_eq_zero.mp (congrArg im hz)⟩
      · simp only [add_im, mul_im, Complex.star_def, conj_re, conj_im, l, m]
        ring
  let r := (q A x).re
  let s := (c * a + star c * b).re
  let d := normSq c * (q A y).re
  have hd : d < 0 := mul_neg_of_pos_of_neg (normSq_pos.mpr hc0) hyn
  have hdisc : 0 ≤ s ^ 2 - 4 * d * r := by
    dsimp [r]
    nlinarith [mul_neg_of_neg_of_pos hd hxp]
  let t := (-s + Real.sqrt (s ^ 2 - 4 * d * r)) / (2 * d)
  have hquad : r + t * s + t ^ 2 * d = 0 := by
    let e := Real.sqrt (s ^ 2 - 4 * d * r)
    have hsq : e ^ 2 = s ^ 2 - 4 * d * r := Real.sq_sqrt hdisc
    change r + ((-s + e) / (2 * d)) * s + ((-s + e) / (2 * d)) ^ 2 * d = 0
    field_simp [hd.ne]
    linear_combination hsq
  have heval : q A (x + ((t : ℂ) * c) • y) = 0 := by
    rw [q_add_smul]
    change q A x + (((t : ℂ) * c) * a + star ((t : ℂ) * c) * b) +
      (normSq ((t : ℂ) * c) : ℂ) * q A y = 0
    simp only [Complex.star_def, map_mul, conj_ofReal, normSq_ofReal]
    have ht : (t : ℂ) * c * a + ((t : ℂ) * star c) * b =
        (t : ℂ) * (c * a + star c * b) := by ring
    rw [Complex.star_def] at ht
    rw [ht]
    apply Complex.ext
    · simpa [r, s, d, pow_two, mul_assoc] using hquad
    · rw [Complex.star_def] at hc
      simp only [add_im, hxi, mul_im, ofReal_re, ofReal_im, hyi, mul_zero, zero_mul,
        add_zero, zero_add, zero_im]
      simp only [add_im, mul_im] at hc
      rw [hc, mul_zero]
  have hu : x + ((t : ℂ) * c) • y ≠ 0 := by
    intro h
    have hx : x = (-((t : ℂ) * c)) • y := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact h
    have hr : (q A x).re ≤ 0 := by
      conv_lhs => rw [hx, q_smul]
      simpa using mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (-((t : ℂ) * c))) hyn.le
    exact (not_le_of_gt hxp) hr
  let u := x + ((t : ℂ) * c) • y
  refine ⟨((‖u‖ : ℂ)⁻¹) • u, ?_, by rw [q_smul, heval, mul_zero]⟩
  simpa [norm_smul] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)

private theorem q_range_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) : Convex ℝ (q A '' Metric.sphere (0 : E) 1) := by
  apply convex_iff_forall_pos.mpr
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hxn : ‖x‖ = 1 := by simpa using hx
  have hyn : ‖y‖ = 1 := by simpa using hy
  let z := a • q A x + b • q A y
  change z ∈ _
  by_cases heq : q A x = q A y
  · refine ⟨x, hx, ?_⟩
    simp only [z, ← heq, ← add_smul, hab, one_smul]
  let δ := q A x - q A y
  have hδ : δ ≠ 0 := sub_ne_zero.mpr heq
  let B : E →ₗ[ℂ] E := star δ • (A - z • LinearMap.id)
  have hB (w : E) (hw : ‖w‖ = 1) : q B w = star δ * (q A w - z) := by
    simp [B, q, inner_self_eq_norm_sq_to_K, hw]
  have hxB : q B x = (b * normSq δ : ℝ) := by
    rw [hB x hxn]
    have hz : q A x - z = (b : ℂ) * δ := by
      simp only [z, δ, Complex.real_smul]
      have hcast : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -q A x * hcast
    rw [hz, ofReal_mul, Complex.star_def]
    calc
      _ = (b : ℂ) * (δ * (starRingEnd ℂ) δ) := by ring
      _ = _ := by rw [mul_conj]
  have hyB : q B y = (-a * normSq δ : ℝ) := by
    rw [hB y hyn]
    have hz : q A y - z = -(a : ℂ) * δ := by
      simp only [z, δ, Complex.real_smul]
      have hcast : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -q A y * hcast
    rw [hz, ofReal_mul, ofReal_neg, Complex.star_def]
    calc
      _ = -(a : ℂ) * (δ * (starRingEnd ℂ) δ) := by ring
      _ = _ := by rw [mul_conj]
  obtain ⟨w, hwn, hw⟩ := q_zero_between B x y (by simpa [hxB] using mul_pos hb (normSq_pos.mpr hδ))
    (by simpa [hyB] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (normSq_pos.mpr hδ))
    (by simp [hxB]) (by simp [hyB])
  rw [hB w hwn] at hw
  have hstar : star δ ≠ 0 := by simpa using hδ
  exact ⟨w, by simpa using hwn, sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hstar)⟩

theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ M
  let A := Matrix.toEuclideanLin M
  let S := Metric.sphere (0 : EuclideanSpace ℂ n) 1
  let W := q A '' S
  have hcont : Continuous (q A) := continuous_id.inner (A.continuous_of_finiteDimensional)
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z, hz, hmin⟩ := (hS.image hcont).exists_isMinOn (hne.image _) continuous_norm.continuousOn
  obtain ⟨x, hx, hval⟩ := hz
  have hxn : ‖x‖ = 1 := by simpa [S] using hx
  have hmin' (w : ℂ) (hw : w ∈ W) : ‖z‖ ≤ ‖w‖ := hmin hw
  refine ⟨x, hxn, ?_, ?_⟩
  · intro y hy
    have h := hmin' (q A y) ⟨y, by simpa [S] using hy, rfl⟩
    change ‖q A x‖ ^ 2 ≤ ‖q A y‖ ^ 2
    rw [hval]
    gcongr
  change IsGreatest _ ‖q A x‖
  rw [hval]
  constructor
  · by_cases hz0 : z = 0
    · exact ⟨0, by simp, by simp [hz0]⟩
    let v : ℂ := ((‖z‖ : ℂ)⁻¹) * z
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hv : ‖v‖ = 1 := by simp [v, hzpos.ne']
    have hzmem : z ∈ W := ⟨x, hx, hval⟩
    let : Nonempty W := ⟨⟨z, hzmem⟩⟩
    have hi : ‖(0 : ℂ) - z‖ = ⨅ w : W, ‖(0 : ℂ) - w‖ := by
      simp only [zero_sub, norm_neg]
      exact le_antisymm (le_ciInf fun w => hmin' w w.property)
        (ciInf_le (f := fun w : W => ‖(w : ℂ)‖)
          ⟨(0 : ℝ), Set.forall_mem_range.mpr fun w => norm_nonneg (w : ℂ)⟩ ⟨z, hzmem⟩)
    have hsep := (norm_eq_iInf_iff_real_inner_le_zero (q_range_convex A) hzmem).mp hi
    have hunit (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) : ‖z‖ ≤ (star v * q A u).re := by
      have ht := hsep (q A u) ⟨u, by simpa [S] using hu, rfl⟩
      have ht' : normSq z ≤ (star z * q A u).re := by
        simp only [Complex.inner, zero_sub, map_neg] at ht
        rw [mul_neg, neg_re, sub_mul, mul_conj, sub_re, ofReal_re,
          mul_comm (q A u)] at ht
        rw [Complex.star_def]
        linarith
      have hn : normSq z = ‖z‖ ^ 2 := by rw [Complex.sq_norm]
      rw [hn] at ht'
      have hh := (le_div_iff₀ hzpos).2 (by simpa [pow_two] using ht' :
        ‖z‖ * ‖z‖ ≤ ((star z) * q A u).re)
      simp only [v, Complex.star_def, map_mul, conj_ofReal,
        ← ofReal_inv, mul_assoc, re_ofReal_mul]
      simpa only [div_eq_inv_mul, Complex.star_def] using hh
    refine ⟨v, hv.le, ?_⟩
    intro y
    change ‖z‖ * ‖y‖ ^ 2 ≤ (star v * q A y).re
    by_cases hy : y = 0
    · simp [hy, q]
    let u := ((‖y‖ : ℂ)⁻¹) • y
    have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hyp.ne']
    have hm := hunit u hu
    rw [q_smul] at hm
    rw [normSq_inv, normSq_ofReal] at hm
    have he : (star v * ((‖y‖ ^ 2)⁻¹ : ℝ) * q A y).re =
        (‖y‖ ^ 2)⁻¹ * (star v * q A y).re := by
      rw [mul_comm (star v), mul_assoc]
      rw [re_ofReal_mul]
    rw [← pow_two, ← mul_assoc, he, ← div_eq_inv_mul] at hm
    exact (le_div_iff₀ (sq_pos_of_pos hyp)).mp hm
  · rintro d ⟨v, hv, hs⟩
    have h := hs x
    change d * ‖x‖ ^ 2 ≤ (star v * q A x).re at h
    rw [hxn, hval] at h
    simp only [one_pow, mul_one] at h
    exact h.trans ((re_le_norm _).trans (by
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) hv))
