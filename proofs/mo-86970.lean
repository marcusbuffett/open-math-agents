import OMAStatements.S_mo_86970

open MeasureTheory Set OMA.S_mo_86970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro h
  let g (x : Fin 2 → ℝ) := Real.sqrt (x 0 * x 1)
  have hpos (x : Fin 2 → ℝ) (hx : x ∈ positiveOrthant 2) : 0 < g x :=
    Real.sqrt_pos.2 (mul_pos (hx 0) (hx 1))
  have hhom (t : ℝ) (ht : 0 < t) (x : Fin 2 → ℝ) (_ : x ∈ positiveOrthant 2) :
      g (t • x) = t * g x := by
    change Real.sqrt ((t * x 0) * (t * x 1)) = _
    rw [show (t * x 0) * (t * x 1) = t ^ 2 * (x 0 * x 1) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hc : ConcaveOn ℝ (positiveOrthant 2) g := by
    constructor
    · intro x hx y hy a b ha hb hab i
      change 0 < a * x i + b * y i
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_add] at hab
        simp [hab, hy i]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
    · intro x hx y hy a b ha hb _
      change a * Real.sqrt (x 0 * x 1) + b * Real.sqrt (y 0 * y 1) ≤
        Real.sqrt ((a * x 0 + b * y 0) * (a * x 1 + b * y 1))
      have hroot (c d e : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
          Real.sqrt (c * d) * Real.sqrt (c * e) = c * Real.sqrt (d * e) := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul hd]
        calc
          Real.sqrt c * Real.sqrt d * (Real.sqrt c * Real.sqrt e) =
              Real.sqrt c ^ 2 * (Real.sqrt d * Real.sqrt e) := by ring
          _ = _ := by rw [Real.sq_sqrt hc]
      let f : Fin 2 → ℝ := ![a * x 0, b * y 0]
      let j : Fin 2 → ℝ := ![a * x 1, b * y 1]
      have hf (i : Fin 2) : 0 ≤ f i := by
        fin_cases i
        · exact mul_nonneg ha (hx 0).le
        · exact mul_nonneg hb (hy 0).le
      have hj (i : Fin 2) : 0 ≤ j i := by
        fin_cases i
        · exact mul_nonneg ha (hx 1).le
        · exact mul_nonneg hb (hy 1).le
      have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hj
      simp only [Fin.sum_univ_two, f, j, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
      rw [hroot a _ _ ha (hx 0).le, hroot b _ _ hb (hy 0).le,
        ← Real.sqrt_mul (add_nonneg (mul_nonneg ha (hx 0).le) (mul_nonneg hb (hy 0).le))] at hcs
      exact hcs
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant 2) := by
    apply ContDiffOn.sqrt
    · exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).mul
        (contDiff_apply ℝ ℝ (1 : Fin 2))).contDiffOn
    · intro x hx
      exact ne_of_gt (mul_pos (hx 0) (hx 1))
  let x : positiveOrthant 2 := ⟨![1, 4], by intro i; fin_cases i <;> norm_num⟩
  let y : positiveOrthant 2 := ⟨![2, 2], by intro i; fin_cases i <;> norm_num⟩
  have hxy : x ≠ y := by
    intro hxy
    have h0 := congrArg (fun z : positiveOrthant 2 => z.val 0) hxy
    norm_num [x, y] at h0
  have heq : Measure.dirac x = Measure.dirac y := h 2 (by omega) g hpos hhom hc hs
    (Measure.dirac x) (Measure.dirac y) (by
      intro k p
      have hg : g (fun i => x.val i * p.val i) = g (fun i => y.val i * p.val i) := by
        apply congrArg Real.sqrt
        change (1 * p.val 0) * (4 * p.val 1) = (2 * p.val 0) * (2 * p.val 1)
        ring
      rw [moment, moment, integral_dirac, integral_dirac, hg])
  have hset := congrArg (fun μ : Measure (positiveOrthant 2) => μ {x}) heq
  simp [Measure.dirac_apply', Ne.symm hxy] at hset
