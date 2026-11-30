import OMAStatements.S_mo_337263

open OMA.S_mo_337263
open scoped BigOperators

private noncomputable def e (s : ℝ) (i : Fin 3) : ℝ := Real.exp (2 * (i.val : ℝ) * s)

private noncomputable def z (s : ℝ) : ℝ := ∑ i, e s i

private noncomputable def categorical (s : ℝ) (i : Fin 3) : ℝ := e s i / z s

private theorem ez_pos (s : ℝ) : 0 < z s := by
  unfold z
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem categorical_pos (s : ℝ) (i : Fin 3) : 0 < categorical s i :=
  div_pos (Real.exp_pos _) (ez_pos s)

private theorem categorical_sum (s : ℝ) : ∑ i, categorical s i = 1 := by
  simp only [categorical, ← Finset.sum_div]
  change z s / z s = 1
  exact div_self (ne_of_gt (ez_pos s))

private noncomputable def time (t : ℝ) : ℝ := 1 - Real.exp (-t)

private theorem time_deriv (t : ℝ) : HasDerivAt time (Real.exp (-t)) t := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) t :=
    (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x))
      (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t hneg
  have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x))
      (0 - Real.exp (-t) * (-1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  change HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t
  simpa only [time, mul_neg, mul_one, zero_sub, neg_neg] using h

private theorem e_deriv (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => e (time s) i)
      (e (time t) i * (2 * (i.val : ℝ) * Real.exp (-t))) t := by
  exact (Real.hasDerivAt_exp _).comp t ((time_deriv t).const_mul _)

private theorem log_ratio (s : ℝ) (i : Fin 3) :
    Real.log (categorical s i / categorical 1 i) =
      2 * (i.val : ℝ) * (s - 1) + (Real.log (z 1) - Real.log (z s)) := by
  rw [Real.log_div (ne_of_gt (categorical_pos _ _)) (ne_of_gt (categorical_pos _ _))]
  unfold categorical e
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (ez_pos _)),
    Real.log_div (Real.exp_ne_zero _) (ne_of_gt (ez_pos _)),
    Real.log_exp, Real.log_exp]
  ring

private theorem flow (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => categorical (time s) i)
      (fisherDescent (categorical 1) (categorical (time t)) i) t := by
  have hz : HasDerivAt (fun s => z (time s))
      (∑ j : Fin 3, e (time t) j * (2 * (j.val : ℝ) * Real.exp (-t))) t :=
    HasDerivAt.fun_sum fun j _ => e_deriv t j
  have h := (e_deriv t i).div hz (ne_of_gt (ez_pos (time t)))
  apply h.congr_deriv
  unfold fisherDescent
  simp only [log_ratio]
  rw [Finset.sum_congr rfl (fun j _ => mul_add (categorical (time t) j) _ _),
    Finset.sum_add_distrib, ← Finset.sum_mul, categorical_sum, one_mul]
  have hSum :
      (∑ j : Fin 3, categorical (time t) j * (2 * (j.val : ℝ) * (time t - 1))) =
      -(∑ j : Fin 3, e (time t) j * (2 * (j.val : ℝ) * Real.exp (-t))) / z (time t) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold categorical time
    ring
  rw [hSum, show time t - 1 = -Real.exp (-t) by unfold time; ring]
  unfold categorical
  field_simp [ne_of_gt (ez_pos (time t))]
  ring

private theorem poly_of_normal (a b c t : ℝ)
    (h : normalValue a b c (categorical (time t)) = 0) :
    a + b * Real.exp (time t) + c * (Real.exp (time t)) ^ 2 = 0 := by
  have hs : 0 < Real.sqrt (z (time t)) := Real.sqrt_pos_of_pos (ez_pos _)
  have hSqrt (i : Fin 3) :
      Real.sqrt (categorical (time t) i) =
        Real.exp ((i.val : ℝ) * time t) / Real.sqrt (z (time t)) := by
    unfold categorical e
    rw [Real.sqrt_div (Real.exp_pos _).le]
    congr 1
    rw [show 2 * (i.val : ℝ) * time t = (i.val : ℝ) * time t + (i.val : ℝ) * time t by ring,
      Real.exp_add, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [normalValue, hSqrt] at h
  norm_num at h
  have hExp : Real.exp (2 * time t) = (Real.exp (time t)) ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  rw [hExp] at h
  field_simp [ne_of_gt hs] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_337263.main := by
  refine ⟨categorical 1, categorical ∘ time,
    ⟨categorical_pos 1, categorical_sum 1⟩,
    fun t => ⟨categorical_pos _, categorical_sum _⟩, flow, ?_⟩
  intro t₀ t₁ t₂ h₀ h₁ a b c ha hb hc
  let x := Real.exp (time t₀)
  let y := Real.exp (time t₁)
  let w := Real.exp (time t₂)
  have hmono : StrictMono (fun t => Real.exp (time t)) := by
    intro s t hst
    apply Real.exp_lt_exp.mpr
    unfold time
    have hh := Real.exp_lt_exp.mpr (neg_lt_neg hst)
    linarith
  have hxy : x < y := hmono h₀
  have hyw : y < w := hmono h₁
  have hx : a + b * x + c * x ^ 2 = 0 := poly_of_normal a b c t₀ ha
  have hy : a + b * y + c * y ^ 2 = 0 := poly_of_normal a b c t₁ hb
  have hw : a + b * w + c * w ^ 2 = 0 := poly_of_normal a b c t₂ hc
  have hsub (u v : ℝ) (hu : a + b * u + c * u ^ 2 = 0)
      (hv : a + b * v + c * v ^ 2 = 0) (hlt : u < v) : b + c * (v + u) = 0 := by
    have hp : (v - u) * (b + c * (v + u)) = 0 := by linear_combination hv - hu
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (ne_of_gt hlt))
  have hbc₀ := hsub x y hx hy hxy
  have hbc₁ := hsub y w hy hw hyw
  have hC : c = 0 := by
    have hprod : c * (w - x) = 0 := by linear_combination hbc₁ - hbc₀
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr (ne_of_gt (hxy.trans hyw)))
  have hB : b = 0 := by simpa [hC] using hbc₀
  exact ⟨by simpa [hB, hC] using hx, hB, hC⟩
