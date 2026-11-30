import OMAStatements.S_mo_395826
import Mathlib

open Complex Filter Set OMA.S_mo_395826
open scoped Topology

private theorem norm_cos_sub_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cos z - 1‖ ≤ ‖z‖ ^ 2 := by
  have h₁ : ‖z * I‖ = ‖z‖ := by simp
  have h₂ : ‖-z * I‖ = ‖z‖ := by simp
  let u := exp (z * I) - 1 - z * I
  let v := exp (-z * I) - 1 - (-z * I)
  have he : (2 : ℂ) * (cos z - 1) = u + v := by
    dsimp [u, v]
    rw [mul_sub, two_cos]
    ring
  have h := norm_add_le u v
  rw [← he, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  have hu := norm_exp_sub_one_sub_id_le (h₁.symm ▸ hz)
  have hv := norm_exp_sub_one_sub_id_le (h₂.symm ▸ hz)
  rw [h₁] at hu
  rw [h₂] at hv
  change ‖u‖ ≤ _ at hu
  change ‖v‖ ≤ _ at hv
  linarith

private theorem factor_summable (z : ℂ) : Summable (fun n ↦ ‖factor z n - 1‖) := by
  have hs : Summable (fun n : ℕ ↦ ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    have h' := (summable_nat_add_iff 1).2 h
    simpa using h'.mul_left (‖z‖ ^ 2)
  apply hs.of_norm_bounded_eventually
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : ‖z‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hpos : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hnorm : ‖(2 : ℂ) * n + 1‖ = 2 * (n : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_cos_sub_one (z := z / (2 * n + 1)) ?_).trans ?_
  · rw [norm_div, hnorm, div_le_one hpos]
    linarith
  · rw [norm_div, hnorm, div_pow, div_eq_mul_one_div]
    gcongr
    linarith

private theorem product_of_summable {f : ℕ → ℂ} (hf : Summable (fun n ↦ ‖f n - 1‖)) :
    Multipliable f := by
  have h := multipliable_one_add_of_summable hf
  convert h using 1
  funext n
  ring

private theorem product_converges (z : ℂ) : Multipliable (factor z) :=
  product_of_summable (factor_summable z)

private theorem norm_factor_le (x y : ℝ) (n : ℕ) :
    ‖factor ((x : ℂ) + y * I) n‖ ≤ ‖factor ((y : ℂ) * I) n‖ := by
  let d : ℝ := 2 * n + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have he : (2 * (n : ℂ) + 1) = (d : ℂ) := by push_cast [d]; rfl
  simp only [factor, he, add_div, mul_div_right_comm, ← ofReal_div]
  rw [cos_mul_I, ← ofReal_cosh, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  let w : ℂ := (x / d : ℝ) + (y / d : ℝ) * I
  change ‖cos w‖ ≤ Real.cosh (y / d)
  have h := norm_add_le (exp (w * I)) (exp (-w * I))
  rw [← two_cos, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, norm_exp, norm_exp] at h
  rw [Real.cosh_eq]
  have h1 : (w * I).re = -(y / d) := by simp [w, add_mul, mul_assoc]
  have h2 : (-w * I).re = y / d := by rw [neg_mul, neg_re, h1, neg_neg]
  rw [h1, h2] at h
  linarith

private theorem norm_product_le {f g : ℕ → ℂ} (hf : Multipliable f) (hg : Multipliable g)
    (h : ∀ n, ‖f n‖ ≤ ‖g n‖) : ‖∏' n, f n‖ ≤ ‖∏' n, g n‖ := by
  refine le_of_tendsto_of_tendsto' hf.hasProd.tendsto_prod_nat.norm
    hg.hasProd.tendsto_prod_nat.norm (fun n ↦ ?_)
  simp only [norm_prod]
  exact Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h i)

theorem OMA.solution : type_of% @OMA.S_mo_395826.main := by
  refine ⟨product_converges, ?_, ?_⟩
  · intro x y
    unfold F
    exact norm_product_le (product_converges _) (product_converges _) (norm_factor_le x y)
  · intro y a ε hε
    let C := ‖F ((y : ℂ) * I)‖
    have hsmall : Tendsto (fun n : ℕ ↦ ‖Complex.sinh ((y : ℂ) / (2 * (n : ℂ) + 1))‖ * C)
        atTop (𝓝 0) := by
      have hd : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
      have hz : Tendsto (fun n : ℕ ↦ y / (2 * (n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hd
      have hz' := (Complex.continuous_ofReal.tendsto 0).comp hz
      have hz'' : Tendsto (fun n : ℕ ↦ (y : ℂ) / (2 * (n : ℂ) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hz'
      have hh := ((Complex.continuous_sinh.tendsto 0).comp hz'').norm.mul_const C
      simpa [Function.comp_def] using hh
    have hx : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * (Real.pi / 2)) atTop atTop := by
      apply Tendsto.atTop_mul_const (Real.pi_div_two_pos)
      exact tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn, hna⟩ := (hsmall.eventually (gt_mem_nhds hε)).and (hx.eventually_ge_atTop a) |>.exists
    let x : ℝ := (2 * (n : ℝ) + 1) * (Real.pi / 2)
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    refine ⟨x, hna, ?_⟩
    have hb : ‖factor z n‖ = ‖Complex.sinh ((y : ℂ) / (2 * (n : ℂ) + 1))‖ := by
      have hd : (2 * (n : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (show 2 * (n : ℝ) + 1 ≠ 0 by positivity)
      have h : (x : ℂ) / (2 * (n : ℂ) + 1) = (Real.pi : ℂ) / 2 := by
        push_cast [x]
        field_simp
      simp only [factor, z, add_div, mul_div_right_comm, h, cos_add_mul_I,
        cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_sub, norm_neg, norm_mul, norm_I, mul_one]
    have hg := product_converges ((y : ℂ) * I)
    let tail (i : ℕ) : ℂ := if i = n then 1 else factor z i
    have hm : Multipliable tail := by
      apply product_of_summable
      apply (factor_summable z).of_norm_bounded
      intro i
      by_cases h : i = n
      · simp [tail, h]
      · simp [tail, h]
    have htail : ‖∏' i, tail i‖ ≤ C := by
      apply norm_product_le hm hg
      intro i
      unfold tail
      split
      · rw [norm_one]
        have hd : (2 * (i : ℂ) + 1) = ((2 * (i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        simp only [factor, hd, mul_div_right_comm, ← ofReal_div, cos_mul_I, ← ofReal_cosh,
          norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
        exact Real.one_le_cosh _
      · exact norm_factor_le x y i
    change ‖F z‖ < ε
    have hu : Multipliable (Function.update (factor z) n 1) := by
      convert hm using 1
      funext i
      by_cases h : i = n <;> simp [h, tail, Function.update]
    rw [F, Multipliable.tprod_eq_mul_tprod_ite' n hu, norm_mul, hb]
    exact (mul_le_mul_of_nonneg_left htail (norm_nonneg _)).trans_lt hn
