import OMAStatements.S_mo_133655

open OMA.S_mo_133655
open scoped ContDiff

private noncomputable def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

private theorem primitiveDeriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem primitiveSmooth {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (primitive f) := by
  have hd := funext fun x => (primitiveDeriv hf.continuous x).deriv
  rw [contDiff_succ_iff_deriv, hd]
  refine ⟨fun x => (primitiveDeriv hf.continuous x).differentiableAt, ?_, hf⟩
  simp

private theorem fourthPrimitive (f : ℝ → ℝ) (hf : Continuous f) :
    ContDiff ℝ 4 (primitive (primitive (primitive (primitive f)))) ∧
      iteratedDeriv 4 (primitive (primitive (primitive (primitive f)))) = f := by
  have h₀ : ContDiff ℝ 0 f := contDiff_zero.mpr hf
  have h₁ : ContDiff ℝ (1 : ℕ) (primitive f) := primitiveSmooth (n := 0) h₀
  have h₂ : ContDiff ℝ (2 : ℕ) (primitive (primitive f)) := primitiveSmooth h₁
  have h₃ : ContDiff ℝ (3 : ℕ) (primitive (primitive (primitive f))) := primitiveSmooth h₂
  refine ⟨primitiveSmooth h₃, ?_⟩
  have hd₁ := funext fun x => (primitiveDeriv hf x).deriv
  have hd₂ := funext fun x => (primitiveDeriv h₁.continuous x).deriv
  have hd₃ := funext fun x => (primitiveDeriv h₂.continuous x).deriv
  have hd₄ := funext fun x => (primitiveDeriv h₃.continuous x).deriv
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ', hd₄,
      show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ', hd₃,
      show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', hd₂, iteratedDeriv_one, hd₁]

private theorem sqrtAbs (x y : ℝ) :
    abs (Real.sqrt (abs x) - Real.sqrt (abs y)) ≤ Real.sqrt (abs (x - y)) := by
  have h0 := Real.sqrt_nonneg |x|
  have h1 := Real.sqrt_nonneg |y|
  have hs0 := Real.sq_sqrt (abs_nonneg x)
  have hs1 := Real.sq_sqrt (abs_nonneg y)
  have hs2 := Real.sq_sqrt (abs_nonneg (x - y))
  have hd : abs (abs x - abs y) ≤ abs (x - y) := abs_abs_sub_abs_le_abs_sub _ _
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs]
  rcases le_total (Real.sqrt |x|) (Real.sqrt |y|) with h | h
  · have hh := mul_nonneg h0 (sub_nonneg.mpr h)
    have hb := (abs_le.mp hd).1
    nlinarith
  · have hh := mul_nonneg h1 (sub_nonneg.mpr h)
    have hb := (abs_le.mp hd).2
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_133655.main := by
  classical
  let p : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let F (x : Plane) := 1 + Real.sqrt |p x|
  let f (t : ℝ) := 1 + Real.sqrt |t|
  let v := primitive (primitive (primitive (primitive f)))
  have hf : Continuous f := by fun_prop
  have ⟨hv, hd⟩ := fourthPrimitive f hf
  let u : Plane → ℝ := v ∘ p
  have hpart (i : Fin 4 → Fin 2) (x : Plane) :
      partialFour u i x = (∏ k : Fin 4, (if i k = 0 then 1 else 0 : ℝ)) * F x := by
    rw [partialFour, show u = v ∘ p from rfl, p.iteratedFDeriv_comp_right hv x (by decide),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hd]
    simp only [p, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, f, F, eq_comm]
  have hzero : partialFour u (fun _ => 0) = F := by
    funext x
    simp [hpart]
  have hbi : biharmonic u = F := by
    funext x
    simp [biharmonic, hpart, Fin.sum_univ_two, Fin.prod_univ_four]
  have hcoord (x y : Plane) : |p x - p y| ≤ dist x y := by
    change |x 0 - y 0| ≤ dist x y
    exact (Real.dist_eq _ _).symm ▸ PiLp.dist_apply_le x y (0 : Fin 2)
  have hF (x y : Plane) : |F x - F y| ≤ dist x y ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have he : F x - F y = Real.sqrt |p x| - Real.sqrt |p y| := by dsimp [F]; ring
    rw [he]
    exact (sqrtAbs _ _).trans (Real.sqrt_le_sqrt (hcoord _ _))
  let S : Set Plane := Metric.ball 0 1
  have hS0 : (0 : Plane) ∈ S := Metric.mem_ball_self zero_lt_one
  have hbound (x : Plane) (hx : x ∈ S) : Real.sqrt |p x| ≤ 1 := by
    have h' := (hcoord x 0).trans (Metric.mem_ball.mp hx).le
    simp only [map_zero, sub_zero] at h'
    simpa using Real.sqrt_le_sqrt h'
  have hnorm : holderNorm (1 / 2) S (fun x => 1 - F x) < holderNorm (1 / 2) S F := by
    unfold holderNorm
    have hsem : seminorm (1 / 2) S (fun x => 1 - F x) = seminorm (1 / 2) S F := by
      unfold seminorm
      apply congrArg sSup
      ext a
      have he (x y) : |1 - F x - (1 - F y)| = |F x - F y| := by
        rw [show 1 - F x - (1 - F y) = -(F x - F y) by ring, abs_neg]
      change (∃ x ∈ S, ∃ y ∈ S, a = |1 - F x - (1 - F y)| / dist x y ^ (1 / 2 : ℝ)) ↔ _
      simp only [he] <;> rfl
    rw [hsem, add_lt_add_iff_right]
    have hleft : supNorm S (fun x => 1 - F x) ≤ 1 := by
      unfold supNorm
      apply csSup_le (s := {v | ∃ x ∈ S, v = |1 - F x|}) ⟨|1 - F 0|, 0, hS0, rfl⟩
      rintro z ⟨x, hx, rfl⟩
      rw [show 1 - F x = -Real.sqrt |p x| by dsimp [F]; ring,
        abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hbound x hx
    let w : Plane := PiLp.single 2 0 (1 / 4 : ℝ)
    have hw : w ∈ S := by
      change dist w 0 < 1
      rw [dist_zero_right, PiLp.norm_single]
      norm_num
    apply hleft.trans_lt
    refine lt_of_lt_of_le ?_ (le_csSup ?_ ⟨w, hw, rfl⟩)
    · have hw' : p w = 1 / 4 := by simp [p, w]
      change 1 < abs (1 + Real.sqrt (abs (p w)))
      rw [hw', abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num), abs_of_nonneg (by positivity)]
      have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    · refine ⟨2, ?_⟩
      rintro z ⟨x, hx, rfl⟩
      rw [abs_of_nonneg (by dsimp [F]; positivity)]
      dsimp [F]
      linarith [hbound x hx]
  refine ⟨u, hv.comp_continuousLinearMap, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : ∀ k, i k = 0
    · have he : partialFour u i = F := by
        funext x
        simp [hpart, hi]
      rw [he]
      exact ⟨1, zero_le_one, fun x _ y _ => by simpa using hF x y⟩
    · push Not at hi
      obtain ⟨k, hk⟩ := hi
      have he (x) : partialFour u i x = 0 := by
        rw [hpart, Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk), zero_mul]
      exact ⟨0, le_rfl, fun x _ y _ => by simp [he]⟩
  · simp [hbi, hzero]
  · simpa only [hzero, hbi] using hnorm
  · rw [hzero]
    rintro ⟨C, hC, h⟩
    let t : ℝ := 1 / (4 * (C + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht₁ : t ≤ 1 / 4 := by
      dsimp [t]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    let w : Plane := PiLp.single 2 0 (t ^ 4)
    have hdist : dist w 0 = t ^ 4 := by
      rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hw : w ∈ Metric.ball (0 : Plane) (1 / 2) := by
      rw [Metric.mem_ball, hdist]
      have hl := pow_le_pow_left₀ ht.le ht₁ 4
      norm_num at hl ⊢
      linarith
    have hw' : p w = t ^ 4 := by simp [p, w]
    have hroot : Real.sqrt (t ^ 4) = t ^ 2 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hpow : (t ^ 4) ^ (3 / 4 : ℝ) = t ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    have hh := h w hw 0 (Metric.mem_ball_self (by norm_num))
    rw [hdist, hpow] at hh
    have ha : |F w - F 0| = t ^ 2 := by
      simp [F, hw', abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4), hroot]
    rw [ha] at hh
    have hh' : t ^ 2 ≤ t ^ 2 * (C * t) := hh.trans_eq (by ring)
    have hsmall : C * t < 1 := by
      dsimp [t]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    exact (not_lt_of_ge hh') (by simpa using mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos ht))
