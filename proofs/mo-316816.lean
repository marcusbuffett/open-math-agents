import OMAStatements.S_mo_316816
import Mathlib

open Filter Asymptotics Polynomial OMA.S_mo_316816

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c h
  have hnode : Function.Injective (@node T) := by
    intro a b hab
    apply Fin.ext
    simp only [node, inv_inj, Nat.cast_inj, Nat.add_right_cancel_iff] at hab
    exact hab
  have hm (t : Fin (T + 1)) :
      ∑ i : Fin (T + 1), weight i * node i ^ t.val = if t = 0 then 1 else 0 := by
    have hdeg : (X ^ t.val : ℝ[X]).degree < (Finset.univ : Finset (Fin (T + 1))).card := by
      rw [degree_X_pow]
      exact_mod_cast (by simpa using t.isLt : t.val < (Finset.univ : Finset (Fin (T + 1))).card)
    have hI := Lagrange.eq_interpolate (v := @node T) hnode.injOn hdeg
    have he := congrArg (eval 0) hI.symm
    have hz : (0 : ℝ) ^ t.val = if t = 0 then 1 else 0 := by
      by_cases ht : t = 0
      · simp [ht]
      · rw [if_neg ht, zero_pow]
        exact fun hz => ht (Fin.ext hz)
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, weight, mul_comm, hz] using he
  have hexact (g : ℕ) :
      (∑ i : Fin (T + 1), weight i *
        ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) =
          c 0 := by
    simp_rw [Nat.cast_pow, Real.log_pow, mul_inv_rev, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t : Fin (T + 1), (∑ i : Fin (T + 1), weight i * node i ^ t.val) *
          (c t * (Real.log (g : ℝ))⁻¹ ^ t.val) := by
        simp only [Finset.sum_mul, node]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c 0 := by
        simp only [hm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, Fin.val_zero, pow_zero, mul_one]
  have hterm (i : Fin (T + 1)) :
      (fun g : ℕ => weight i * (b (g ^ (i.val + 1)) -
        ∑ t : Fin (T + 1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val))
        =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    apply IsBigO.const_mul_left
    have hp : Tendsto (fun g : ℕ => g ^ (i.val + 1)) atTop atTop :=
      tendsto_pow_atTop (Nat.succ_ne_zero _)
    refine (h.comp_tendsto hp).trans (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hpos : (0 : ℝ) < g := lt_of_lt_of_le zero_lt_one hg'
    simp only [Function.comp_apply, Nat.cast_pow, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg hpos.le, abs_of_nonneg (pow_nonneg hpos.le _), one_mul]
    exact inv_le_inv₀ (pow_pos hpos _) hpos |>.mpr (by
      exact le_self_pow₀ hg' (Nat.succ_ne_zero _))
  have hsum := IsBigO.fun_sum (s := Finset.univ) fun i _ => hterm i
  apply hsum.congr_left
  intro g
  simp only [mul_sub, Finset.sum_sub_distrib, hexact]
