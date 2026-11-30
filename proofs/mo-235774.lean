import OMAStatements.S_mo_235774

open OMA.S_mo_235774
open scoped BigOperators

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  let f (x : ℝ × ℝ) := x.1 ^ 2
  let g (x : ℝ × ℝ) := -x.1 ^ 2
  let l (x : ℝ × ℝ) := x.1
  let z (_ : ℝ × ℝ) : ℝ := 0
  have hf (x : ℝ × ℝ) : gradComponent f 0 x = 2 * x.1 := by
    simp [gradComponent, f]
  have hg (x : ℝ × ℝ) : gradComponent g 0 x = -(2 * x.1) := by
    simp [gradComponent, g]
  have hf₂ (x : ℝ × ℝ) : gradComponent f 1 x = 0 := by
    norm_num [gradComponent, f]
  have hg₂ (x : ℝ × ℝ) : gradComponent g 1 x = 0 := by
    norm_num [gradComponent, g]
  have hl (x : ℝ × ℝ) : gradComponent l 0 x = 1 := by simp [gradComponent, l]
  have hl₂ (x : ℝ × ℝ) : gradComponent l 1 x = 0 := by norm_num [gradComponent, l]
  have hz (i : Fin 2) (x : ℝ × ℝ) : gradComponent z i x = 0 := by
    fin_cases i <;> norm_num [gradComponent, z]
  constructor
  · refine ⟨f, g, by dsimp [f]; fun_prop, by dsimp [g]; fun_prop, ?_, ?_⟩
    · intro x
      ext i j
      unfold structureTensor
      congr 1
      funext y
      have hneg (i : Fin 2) (p : ℝ × ℝ) : gradComponent g i p = -gradComponent f i p := by
        unfold gradComponent
        split <;> simp [f, g]
      rw [hneg i, hneg j, neg_mul_neg]
    · simp only [Matrix.trace, Fin.sum_univ_two, hessian, Matrix.diag_apply]
      simp_rw [show gradComponent f 0 = fun x ↦ 2 * x.1 by funext x; exact hf x,
        show gradComponent g 0 = fun x ↦ -(2 * x.1) by funext x; exact hg x,
        show gradComponent f 1 = 0 by funext x; exact hf₂ x,
        show gradComponent g 1 = 0 by funext x; exact hg₂ x]
      norm_num [gradComponent, deriv_const_mul, deriv_neg]
  · refine ⟨l, z, by dsimp [l]; fun_prop, by dsimp [z]; fun_prop, ?_, ?_⟩
    · intro x
      ext i j
      have hl' (j : Fin 2) : gradComponent l j = fun _ ↦ if j = 0 then 1 else 0 := by
        funext p
        unfold gradComponent
        split <;> simp [l]
      have hz' (j : Fin 2) : gradComponent z j = fun _ ↦ 0 := funext (hz j)
      unfold hessian
      rw [hl', hz']
      simp [gradComponent]
    · simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, structureTensor, hl, hl₂,
        hz, mul_zero, mul_one, integral_zero, add_zero]
      have h :
          (∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) =
          (∫ t : ℝ, Real.exp (-(t ^ 2))) * (∫ t : ℝ, Real.exp (-(t ^ 2))) := by
        simp_rw [neg_add, Real.exp_add]
        exact integral_prod_mul (μ := volume) (ν := volume)
          (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
      rw [h]
      have hGaussian : (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi := by
        simpa using (integral_gaussian (1 : ℝ))
      rw [hGaussian]
      exact ne_of_gt (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.sqrt_pos.2 Real.pi_pos))
