import OMAStatements.S_mo_73538


open OMA.S_mo_73538

private theorem eval_line (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (x + t • v) p := by
  unfold linePolynomial
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext a
    simp
  rw [h]
  congr 1
  funext i
  change (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X).eval t = x i + t * v i
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp a
  intro x hx y hy s t hs ht hst
  let q := linePolynomial p x (y - x)
  have hd : deriv (fun t : ℝ => q.eval t) = fun t => q.derivative.eval t :=
    funext fun _ => q.deriv
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => q.eval t) := by
    apply convexOn_univ_of_deriv2_nonneg q.differentiable
    · rw [hd]
      exact q.derivative.differentiable
    · intro u
      change 0 ≤ deriv (deriv (fun t : ℝ => q.eval t)) u
      rw [hd, q.derivative.deriv]
      exact hp x (y - x) u
  have hline := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hs ht hst
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, q, eval_line, zero_smul, add_zero,
    one_smul, add_sub_cancel] at hline
  have hxy : x + t • (y - x) = s • x + t • y := by
    ext i
    change x i + t * (y i - x i) = s * x i + t * y i
    linear_combination - x i * hst
  rw [hxy] at hline
  change MvPolynomial.eval (s • x + t • y) p ≤ a
  change MvPolynomial.eval x p ≤ a at hx
  change MvPolynomial.eval y p ≤ a at hy
  exact hline.trans (calc
    _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left hx hs)
      (mul_le_mul_of_nonneg_left hy ht)
    _ = a := by rw [← add_mul, hst, one_mul])
