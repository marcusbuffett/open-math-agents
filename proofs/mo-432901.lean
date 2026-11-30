import OMAStatements.S_mo_432901
import Mathlib

open OMA.S_mo_432901
open Polynomial

private noncomputable def q : ℝ[X] := 1 - X ^ 2

private noncomputable def step (p : ℝ[X]) : ℝ[X] := q * p.derivative

private lemma tanhDeriv (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  change HasDerivAt (fun y => Real.sinh y / Real.cosh y) _ x at h
  rw [he] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private lemma profile_eq :
    (fun x : ℝ => (Real.cosh x)⁻¹ ^ 2) = fun x => q.eval (Real.tanh x) := by
  funext x
  simp [q, Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private lemma hasDeriv_eval (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y => p.eval (Real.tanh y)) ((step p).eval (Real.tanh x)) x := by
  convert (p.hasDerivAt (Real.tanh x)).comp x (tanhDeriv x) using 1 <;>
    first | rfl | simp [step, q, mul_comm]

private lemma iter_deriv (p : ℝ[X]) (n : ℕ) :
    (deriv^[n]) (fun y => p.eval (Real.tanh y)) =
      fun y => ((step^[n]) p).eval (Real.tanh y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext fun y => (hasDeriv_eval _ y).deriv

private lemma solution_eval (p : ℝ[X])
    (h : (step^[4]) p + (-20 + 120 * q) * (step^[2]) p -
      240 * step q * step p +
      (64 + 360 * q ^ 2 + 120 * (step^[2]) q) * p = 0) :
    Solves 20 1 (-60) 64 120 (fun y => q.eval (Real.tanh y))
      (fun y => p.eval (Real.tanh y)) := by
  constructor
  · intro j _
    rw [iter_deriv]
    exact fun y => (hasDeriv_eval _ y).differentiableAt
  · intro x
    have he := congrArg (fun f : ℝ[X] => f.eval (Real.tanh x)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_ofNat, eval_zero] at he
    rw [iter_deriv, iter_deriv, iter_deriv]
    rw [show deriv (fun y => q.eval (Real.tanh y)) =
      (fun y => (step q).eval (Real.tanh y)) from funext fun y => (hasDeriv_eval q y).deriv]
    rw [show deriv (fun y => p.eval (Real.tanh y)) =
      (fun y => (step p).eval (Real.tanh y)) from funext fun y => (hasDeriv_eval p y).deriv]
    dsimp at he ⊢
    linear_combination he

private lemma q_sol :
    (step^[4]) q + (-20 + 120 * q) * (step^[2]) q -
      240 * step q * step q +
      (64 + 360 * q ^ 2 + 120 * (step^[2]) q) * q = 0 := by
  simp [Function.iterate_succ_apply', step, q, derivative_mul, derivative_pow, C_ofNat]
  ring

private lemma dq_sol :
    (step^[4]) (step q) + (-20 + 120 * q) * (step^[2]) (step q) -
      240 * step q * step (step q) +
      (64 + 360 * q ^ 2 + 120 * (step^[2]) q) * step q = 0 := by
  simp [Function.iterate_succ_apply', step, q, derivative_mul, derivative_pow, C_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_432901.main := by
  dsimp only
  rw [profile_eq]
  have hderiv : deriv (fun y => q.eval (Real.tanh y)) =
      fun y => (step q).eval (Real.tanh y) :=
    funext fun y => (hasDeriv_eval q y).deriv
  rw [hderiv]
  have hq (x : ℝ) : |q.eval (Real.tanh x)| ≤ 1 := by
    simp only [q, eval_sub, eval_one, eval_pow, eval_X]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one x).le)]
    nlinarith [sq_nonneg (Real.tanh x)]
  refine ⟨⟨2, ?_⟩, solution_eval _ dq_sol, _, ⟨1, hq⟩, solution_eval _ q_sol, ?_, ?_⟩
  · intro x
    have he : (step q).eval (Real.tanh x) = q.eval (Real.tanh x) * (2 * -Real.tanh x) := by
      simp [step, q, derivative_pow]
    change |(step q).eval (Real.tanh x)| ≤ 2
    rw [he, abs_mul, mul_comm 2, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [mul_le_mul (hq x) (Real.abs_tanh_lt_one x).le
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  · intro c h
    have h' := congrFun h 0
    simp [step, q, derivative_pow] at h'
  · simp [q]
