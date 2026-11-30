import OMAStatements.S_mo_412745
import Mathlib

open OMA.S_mo_412745

private noncomputable def s (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)

private theorem s_pos (r : ℝ) : 0 < s r := by
  unfold s
  positivity

private theorem s_sq (r : ℝ) : s r ^ 2 = 1 + r ^ 2 := by
  unfold s
  rw [Real.sq_sqrt (by positivity)]

private noncomputable def p (c : ℝ) (n : ℕ) (r : ℝ) : ℝ := c / s r ^ n

private theorem s_smooth : ContDiff ℝ 2 s :=
  (show ContDiff ℝ 2 (fun r : ℝ => 1 + r ^ 2) from by fun_prop).sqrt
    (fun _ => by positivity)

private theorem s_deriv (r : ℝ) : HasDerivAt s (r / s r) r := by
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have hd := (Real.hasDerivAt_sqrt (show 1 + r ^ 2 ≠ 0 by positivity)).comp r h
  have hval : r / s r = 1 / (2 * s r) * (2 * r) := by
    field_simp [(s_pos r).ne']
  rw [hval]
  exact hd

private theorem p_deriv (c : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (p c n) (-c * n * r / s r ^ (n + 2)) r := by
  have hs := (s_pos r).ne'
  cases n with
  | zero =>
    have hfun : p c 0 = fun _ => c := by funext x; simp [p]
    simpa [hfun] using hasDerivAt_const r c
  | succ n =>
    have hd := (hasDerivAt_const r c).div ((s_deriv r).pow (n + 1)) (pow_ne_zero _ hs)
    have hval : -c * (n + 1 : ℕ) * r / s r ^ (n + 1 + 2) =
        (0 * s r ^ (n + 1) - c * ((n + 1 : ℕ) * s r ^ n * (r / s r))) /
          (s r ^ (n + 1)) ^ 2 := by
      push_cast
      simp only [zero_mul, zero_sub, pow_add, pow_one]
      field_simp [hs]
    rw [hval]
    exact hd

private theorem pd (c : ℝ) (n : ℕ) :
    deriv (p c n) = fun r => -c * n * r / s r ^ (n + 2) :=
  funext fun r => (p_deriv c n r).deriv

private theorem pdd (c : ℝ) (n : ℕ) (r : ℝ) :
    deriv (deriv (p c n)) r =
      -c * n / s r ^ (n + 2) + c * n * (n + 2) * r ^ 2 / s r ^ (n + 4) := by
  rw [pd]
  have hs := (s_pos r).ne'
  have hd := ((hasDerivAt_id r).const_mul (-c * n)).div ((s_deriv r).pow (n + 2))
    (pow_ne_zero _ hs)
  have h : n + 2 - 1 = n + 1 := by omega
  have hval : -c * n / s r ^ (n + 2) + c * n * (n + 2) * r ^ 2 / s r ^ (n + 4) =
      ((-c * n) * 1 * s r ^ (n + 2) -
        (-c * n) * r * ((n + 2 : ℕ) * s r ^ (n + 2 - 1) * (r / s r))) /
          (s r ^ (n + 2)) ^ 2 := by
    rw [h]
    push_cast
    simp only [mul_one, pow_add, pow_one]
    field_simp [hs]; ring
  rw [hval]
  exact hd.deriv

private theorem p_smooth (c : ℝ) (n : ℕ) : ContDiff ℝ 2 (p c n) :=
  contDiff_const.div (s_smooth.pow n) (fun r => pow_ne_zero n (s_pos r).ne')

private theorem p_even (c : ℝ) (n : ℕ) : Function.Even (p c n) := by
  intro r
  simp [p, s]

private theorem p_pos {c : ℝ} (hc : 0 < c) (n : ℕ) (r : ℝ) :
    0 < p c n r := div_pos hc (pow_pos (s_pos r) n)

theorem OMA.solution : type_of% @OMA.S_mo_412745.main := by
  let c := Real.sqrt 5
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨p (-3) 4, p c 2, p 1 1, p_smooth _ _, p_even _ _, ?_, ?_, ?_⟩
  · refine ⟨p_smooth _ _, p_even _ _, p_pos hc _, ?_, ?_⟩
    · intro r hr
      rw [pdd, pd]
      simp only [p, Nat.cast_ofNat]
      field_simp [(s_pos r).ne', hr.ne']
      linear_combination 8 * s r ^ 10 * s_sq r - s r ^ 10 * hc2
    · rw [pdd]
      norm_num [p, s]
      linear_combination -c * hc2
  · refine ⟨p_smooth _ _, p_even _ _, p_pos one_pos _, ?_, ?_⟩
    · intro r hr
      rw [pdd, pd]
      simp only [p, Nat.cast_one]
      field_simp [(s_pos r).ne', hr.ne']
      linear_combination 3 * s r ^ 8 * s_sq r
    · rw [pdd]
      norm_num [p, s]
  · rintro ⟨a, b, t, h⟩
    have heq (r : ℝ) : 5 * (1 + (b * r + t) ^ 2) = a ^ 2 * (1 + r ^ 2) ^ 2 := by
      have h2 := congrArg (fun x : ℝ => x ^ 2) (h r)
      simp only [p, mul_pow, div_pow, one_pow, pow_one, hc2, s_sq] at h2
      field_simp at h2
      nlinarith
    have ha : 0 < a ^ 2 := by
      have h0 := heq 0
      norm_num at h0
      nlinarith [sq_nonneg t]
    have hz : a ^ 2 = 0 := by
      linear_combination (4 * heq 1 + 4 * heq (-1) - heq 2 - heq (-2) - 6 * heq 0) / 24
    exact ha.ne' hz
