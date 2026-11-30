import OMAStatements.S_mo_307820

open OMA.S_mo_307820
open scoped BigOperators

open Polynomial Complex Set

private theorem weighted_eval (P : ℂ[X]) (z : ℂ) :
    (weightedPolynomial P).eval z = ((rootMultiset P).map fun w =>
      P.eval (z * w) * w / (w - 1) ^ 2).sum := by
  unfold weightedPolynomial
  induction rootMultiset P using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, eval_add, eval_mul, eval_C,
      eval_comp, eval_X, ih]
    rw [mul_comm a z]
    ring

private theorem critical_eval (Q : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).eval z = z ^ (X * Q.derivative).natDegree *
      ((z * Q.derivative.eval z) - star (z * Q.derivative.eval z)) := by
  let p : ℂ[X] := X * Q.derivative
  let d := p.natDegree
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hh : (p.sum fun k c => monomial (d - k) (star c)).eval z =
      z ^ d * star (p.eval z) := by
    conv_rhs => rw [eval_eq_sum]
    change (∑ k ∈ p.support, monomial (d - k) (star (p.coeff k))).eval z =
      z ^ d * star (∑ k ∈ p.support, p.coeff k * z ^ k)
    simp only [star_sum, eval_finsetSum, eval_monomial, Finset.mul_sum,
      star_mul', star_pow]
    simp_rw [show star z = z⁻¹ from (Complex.inv_eq_conj hz).symm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inv_pow, ← div_eq_mul_inv,
      show z ^ (d - k) = z ^ d / z ^ k by
        rw [div_eq_mul_inv]
        exact pow_sub₀ z hz0 (show k ≤ d from le_natDegree_of_mem_supp k hk)]
    ring
  change (X ^ d * p - p.sum fun k c => monomial (d - k) (star c)).eval z = _
  rw [eval_sub, eval_mul, eval_pow, eval_X, hh, ← mul_sub]
  simp only [eval_mul, eval_X, p, d]

private theorem critical_iff (Q : ℂ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).eval z = 0 ↔ (z * Q.derivative.eval z).im = 0 := by
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  rw [critical_eval Q z hz, mul_eq_zero, or_iff_right (pow_ne_zero _ hz0), sub_eq_zero]
  constructor
  · intro he
    have hi := congrArg Complex.im he
    change (z * Q.derivative.eval z).im = -(z * Q.derivative.eval z).im at hi
    linarith
  · intro hi
    exact Complex.ext rfl (by change _ = -_; rw [hi, neg_zero])

private noncomputable def rotate (z : ℂ) (t : ℝ) : ℂ :=
  z * exp ((t : ℂ) * I)

private theorem norm_rotate (z : ℂ) (t : ℝ) : ‖rotate z t‖ = ‖z‖ := by
  simp [rotate, norm_exp_ofReal_mul_I]

private theorem derivative_rotate (Q : ℂ[X]) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u => (Q.eval (rotate z u)).re)
      (-(rotate z t * Q.derivative.eval (rotate z t)).im) t := by
  have h₁ := ((hasDerivAt_id (t : ℂ)).mul_const I).cexp.const_mul z
  have h₂ := (Q.hasDerivAt (rotate z t)).comp (t : ℂ) h₁
  have h₃ := h₂.real_of_complex
  convert h₃ using 1
  · rfl
  simp only [id_eq, one_mul]
  rw [show Q.derivative.eval (rotate z t) * (z * (exp ((t : ℂ) * I) * I)) =
      (rotate z t * Q.derivative.eval (rotate z t)) * I by
    unfold rotate
    ring]
  exact (Complex.mul_I_re _).symm

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  classical
  intro P _ _
  let Q := weightedPolynomial P
  let D : Set ℂ := {z | ‖z‖ = 1}
  have hfun : objective P = fun z => (Q.eval z).re := by
    funext z
    exact congrArg Complex.re (weighted_eval P z).symm
  have hD : D = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp [D]
  have h1 : (1 : ℂ) ∈ D := by simp [D]
  have hcont : Continuous (objective P) := by
    rw [hfun]
    exact Complex.continuous_re.comp Q.continuous
  obtain ⟨z, hz, hmin⟩ := (hD ▸ isCompact_sphere 0 1).exists_isMinOn ⟨1, h1⟩
    hcont.continuousOn
  have hcritical (w : ℂ) (hw : w ∈ D) (hm : IsMinOn (objective P) D w) :
      (criticalPolynomial Q).IsRoot w := by
    have hl : IsLocalMin (fun t => (Q.eval (rotate w t)).re) 0 := by
      apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
      intro t _
      have h := hm (show rotate w t ∈ D by simpa [D, norm_rotate] using hw)
      simpa [hfun, rotate] using h
    have hd := hl.deriv_eq_zero
    rw [(derivative_rotate Q w 0).deriv] at hd
    apply (critical_iff Q w hw).2
    have ht : rotate w 0 = w := by simp [rotate]
    rwa [ht, neg_eq_zero] at hd
  have hsub : ∀ w ∈ candidates Q, w ∈ D := by
    intro w hw
    by_cases hc : criticalPolynomial Q = 0
    · simp [candidates, hc] at hw
      simpa [hw] using h1
    · rw [candidates, if_neg hc] at hw
      exact (Finset.mem_filter.mp hw).2
  by_cases hc : criticalPolynomial Q = 0
  · have hconst (w : ℂ) (hw : w ∈ D) : objective P w = objective P 1 := by
      have hder (t : ℝ) : deriv (fun u => (Q.eval (rotate 1 u)).re) t = 0 := by
        rw [(derivative_rotate Q 1 t).deriv, neg_eq_zero]
        exact (critical_iff Q _ (by simp [norm_rotate])).1 (by simp [hc])
      have hzero := is_const_of_deriv_eq_zero
        (fun t => (derivative_rotate Q 1 t).differentiableAt) hder w.arg 0
      rw [hfun]
      have hw' : exp ((w.arg : ℂ) * I) = w := by
        simpa [show ‖w‖ = 1 from hw] using norm_mul_exp_arg_mul_I w
      simpa [rotate, hw'] using hzero
    refine ⟨1, (show 1 ∈ candidates Q by simp [candidates, hc]), ⟨⟨1, h1, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hconst w hw).ge
    · intro w hw
      exact (hconst w (hsub w hw)).ge
  · have hmem : z ∈ candidates Q := by
      rw [candidates, if_neg hc]
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((mem_roots hc).mpr (hcritical z hz hmin)), hz⟩
    refine ⟨z, hmem, ⟨⟨z, hz, rfl⟩, ?_⟩, fun w hw => hmin (hsub w hw)⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmin hw
