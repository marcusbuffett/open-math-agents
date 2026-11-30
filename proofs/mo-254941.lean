import OMAStatements.S_mo_254941

open OMA.S_mo_254941
open scoped BigOperators

private theorem valueAtOne (n a : ℕ) :
    laguerre n a 1 = (laguerreNumerator n a : ℝ) / n.factorial := by
  unfold laguerre laguerreNumerator
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  push_cast
  simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow, one_pow, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (Real.exp 1 * Real.exp (-1)) *
        ((n.choose j : ℝ) * (-1)^j * ((n + a).descFactorial (n - j) : ℝ)) := by ring
    _ = _ := by rw [← Real.exp_add]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  rw [valueAtOne n a, valueAtOne (n + 1) a, Nat.factorial_succ]
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  constructor
  · simp [div_eq_zero_iff, hnf]
  · intro h
    have hr : (laguerreNumerator n a : ℝ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp [hnf, hr]
