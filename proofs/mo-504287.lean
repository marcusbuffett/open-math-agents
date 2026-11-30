import OMAStatements.S_mo_504287
import Mathlib

open OMA.S_mo_504287

open scoped BigOperators
open Finset MeasureTheory Filter

private theorem signThree_zero : signThree 0 = 0 := by simp [signThree]
private theorem signThree_one : signThree 1 = 1 := by norm_num [signThree]
private theorem signThree_two : signThree 2 = -1 := by
  have h₀ : (2 : ZMod 3) ≠ 0 := by decide
  have h₁ : (2 : ZMod 3) ≠ 1 := by decide
  simp [signThree, h₀, h₁]

private theorem sign_at_nat (n : ℕ) :
    signThree (n : ZMod 3) * Real.sin (2 * Real.pi * n / 3) =
      if (n : ZMod 3) = 0 then 0 else Real.sin (Real.pi / 3) := by
  have hdecomp : n = n % 3 + 3 * (n / 3) := (Nat.mod_add_div n 3).symm
  have hsin : Real.sin (2 * Real.pi * n / 3) = Real.sin (2 * Real.pi * (↑(n % 3 : ℕ) : ℝ) / 3) := by
    have hn : (n : ℝ) = (n % 3 : ℕ) + 3 * (n / 3 : ℕ) := by exact_mod_cast hdecomp
    rw [show 2 * Real.pi * (n : ℝ) / 3 =
      2 * Real.pi * (↑(n % 3 : ℕ) : ℝ) / 3 + (n / 3 : ℕ) * (2 * Real.pi) by rw [hn]; ring,
      Real.sin_add_nat_mul_two_pi]
  have hz : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [hsin, hz]
  interval_cases h : n % 3
  · simp [signThree_zero]
  · simp only [Nat.cast_one, signThree_one, one_mul, if_neg (show (1 : ZMod 3) ≠ 0 from by decide),
      mul_one]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  · change signThree 2 * Real.sin (2 * Real.pi * 2 / 3) =
      if (2 : ZMod 3) = 0 then 0 else Real.sin (Real.pi / 3)
    rw [signThree_two, if_neg (show (2 : ZMod 3) ≠ 0 from by decide), neg_one_mul]
    rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
      Real.sin_two_pi_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, neg_neg]

private theorem abs_sign (a : ZMod 3) : |signThree a| ≤ 1 := by
  unfold signThree
  split_ifs <;> norm_num

private theorem mass (N : ℕ) (hN : 0 < N) :
    Chebyshev.theta ((N - 1 : ℕ) : ℝ) - Real.log 3 ≤
      ∑ n ∈ Finset.range N, if (n : ZMod 3) = 0 then 0
        else ArithmeticFunction.vonMangoldt n := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Finset.sum_filter, sub_le_iff_le_add]
  let w (n : ℕ) := if (n : ZMod 3) = 0 then 0 else ArithmeticFunction.vonMangoldt n
  have hsub : Finset.Ioc 0 (N - 1) ⊆ Finset.range N := by
    intro n hn
    have h := (Finset.mem_Ioc.mp hn).2
    apply Finset.mem_range.mpr
    omega
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; split_ifs <;> positivity
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 (N - 1), (w n + if n = 3 then Real.log 3 else 0) := by
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hp : n.Prime
      · by_cases hz : (n : ZMod 3) = 0
        · have hd : 3 ∣ n := (ZMod.natCast_eq_zero_iff n 3).mp hz
          have he : n = 3 := (Nat.dvd_prime hp).mp hd |>.resolve_left (by decide) |>.symm
          subst n
          have hz' : (3 : ZMod 3) = 0 := by decide
          simp [w, hp, hz']
        · simpa [hp, w, hz, ArithmeticFunction.vonMangoldt_apply_prime hp] using
            (show 0 ≤ if n = 3 then Real.log 3 else 0 by split_ifs <;> positivity)
      · simp only [hp, if_false]
        exact add_nonneg (hw _) (by split_ifs <;> positivity)
    _ ≤ (∑ n ∈ Finset.range N, w n) + Real.log 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n))
        (by split_ifs <;> simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)])

private theorem im_lower {N : ℕ} (hN : 0 < N) (b : ℝ)
    (hb : |b - 1 / 3| ≤ radius N) : lowerAmplitude N ≤ (exponentialSum N b).im := by
  let s : ℝ := Real.sin (Real.pi / 3)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hn (n : ℕ) (hn : n ∈ Finset.range N) :
      (if (n : ZMod 3) = 0 then 0 else s / 2) ≤
        signThree (n : ZMod 3) * Real.sin (2 * Real.pi * n * b) := by
    by_cases h0 : (n : ZMod 3) = 0
    · simp [h0, signThree_zero]
    · have hd := Real.abs_sin_sub_sin_le (2 * Real.pi * n * b) (2 * Real.pi * n / 3)
      have hnle : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
      have hdiff : |2 * Real.pi * (n : ℝ) * b - 2 * Real.pi * n / 3| ≤ s / 2 := by
        rw [show 2 * Real.pi * (n : ℝ) * b - 2 * Real.pi * n / 3 =
          (2 * Real.pi * n) * (b - 1 / 3) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))]
        calc
          _ ≤ (2 * Real.pi * N) * radius N := by gcongr
          _ = s / 2 := by unfold radius s; field_simp; ring
      have hab := abs_sign (n : ZMod 3)
      have hd' : |signThree (n : ZMod 3) *
          (Real.sin (2 * Real.pi * n * b) - Real.sin (2 * Real.pi * n / 3))| ≤ s / 2 := by
        rw [abs_mul]
        exact (mul_le_mul hab (hd.trans hdiff) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hcenter := sign_at_nat n
      simp only [h0, if_false] at hcenter ⊢
      have hh := (abs_le.mp hd').1
      rw [mul_sub, hcenter] at hh
      linarith
  have his : (exponentialSum N b).im =
      ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n *
        (signThree (n : ZMod 3) * Real.sin (2 * Real.pi * n * b)) := by
    unfold exponentialSum
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, mul_assoc]
  have hsum : s / 2 * (∑ n ∈ Finset.range N, if (n : ZMod 3) = 0 then 0
      else ArithmeticFunction.vonMangoldt n) ≤ (exponentialSum N b).im := by
    rw [his, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hm
    have := mul_le_mul_of_nonneg_left (hn n hm) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    by_cases h0 : (n : ZMod 3) = 0 <;> simpa [h0, mul_comm (s / 2)] using this
  apply max_le
  · exact le_trans (by positivity) hsum
  · exact (mul_le_mul_of_nonneg_left (mass N hN) (by positivity)).trans hsum

private theorem theta_eventual :
    ∀ᶠ x : ℝ in atTop, (Real.log 2 / 4) * x ≤ Chebyshev.theta x - Real.log 3 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have ha := Real.isLittleO_log_id_atTop.bound (c := L / 16) (by positivity)
  have hb := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := L / 16) (by positivity)
  have hshift : Tendsto (fun x : ℝ => x + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hshift.eventually ha, hb, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (16 * (L + Real.log 3) / L)] with x hax hbx hx hxl
  have hx0 : 0 ≤ x := by linarith
  have hax' : Real.log (x + 2) ≤ L / 16 * (x + 2) := (le_abs_self _).trans (by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x + 2)] using hax)
  have hbx' : Real.log x ≤ L / 16 * √x := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg x)] using hbx)
  have hmul : 2 * √x * Real.log x ≤ L / 8 * x := by
    have hc := mul_le_mul_of_nonneg_left hbx' (show 0 ≤ 2 * √x by positivity)
    nlinarith [Real.sq_sqrt hx0]
  have hlx := (div_le_iff₀ hL).mp hxl
  have hθ := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  change (x - 1) * L - Real.log (x + 2) - 2 * √x * Real.log x ≤ Chebyshev.theta x at hθ
  change (L / 4) * x ≤ Chebyshev.theta x - Real.log 3
  nlinarith [mul_nonneg hL.le (show 0 ≤ x from hx0)]

theorem OMA.solution : type_of% @OMA.S_mo_504287.main := by
  have estimate (N : ℕ) (hN : 0 < N) :
      2 * radius N * lowerAmplitude N ^ 2 ≤
        ∫ b in (1 / 3 - 1 / (N : ℝ))..(1 / 3 + 1 / (N : ℝ)), ‖exponentialSum N b‖ ^ 2 := by
    have ht : (0 : ℝ) < N := by exact_mod_cast hN
    have hr : 0 ≤ radius N := by
      unfold radius
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
        (by positivity)
    have hr' : radius N ≤ 1 / (N : ℝ) := by
      unfold radius
      apply (div_le_div_iff₀ (by positivity) ht).mpr
      nlinarith [Real.sin_le_one (Real.pi / 3), Real.pi_gt_three]
    let f (b : ℝ) := ‖exponentialSum N b‖ ^ 2
    have hc : Continuous f := by unfold f exponentialSum; fun_prop
    calc
      _ = ∫ _ in (1 / 3 - radius N)..(1 / 3 + radius N), lowerAmplitude N ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ b in (1 / 3 - radius N)..(1 / 3 + radius N), f b := by
        apply intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)
        intro b hb
        have hab : |b - 1 / 3| ≤ radius N :=
          abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
        have hb' := (im_lower hN b hab).trans (Complex.im_le_norm _)
        exact pow_le_pow_left₀ (le_max_left _ _) hb' _
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        (by linarith) (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)
  refine ⟨?_, estimate, ?_⟩
  · let χ : DirichletCharacter ℝ 3 :=
      { toFun := signThree
        map_one' := signThree_one
        map_mul' := by
          intro x y
          have hclass : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
          rcases hclass x with rfl | rfl | rfl <;>
            rcases hclass y with rfl | rfl | rfl <;>
            simp only [zero_mul, mul_zero, one_mul, mul_one,
              show (2 : ZMod 3) * 2 = 1 from by decide, signThree_zero, signThree_one, signThree_two]
          norm_num
        map_nonunit' := by
          intro x hx
          have hx' : x = 0 := by
            by_contra hh
            exact hx (isUnit_iff_ne_zero.mpr hh)
          rw [hx', signThree_zero] }
    refine ⟨χ, ?_, fun _ => rfl⟩
    intro h
    have hh := congrArg (fun a : DirichletCharacter ℝ 3 => a (2 : ZMod 3)) h
    change signThree 2 = (1 : DirichletCharacter ℝ 3) (2 : ZMod 3) at hh
    rw [signThree_two, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))] at hh
    norm_num at hh
  · let s := Real.sin (Real.pi / 3)
    let a := s * Real.log 2 / 16
    have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have ha : 0 < a := div_pos (mul_pos hs (Real.log_pos (by norm_num))) (by norm_num)
    refine ⟨s * a ^ 2 / (2 * Real.pi), by positivity, ?_⟩
    have ht : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge b
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      exact hk.trans (by exact_mod_cast (show k ≤ n - 1 by omega))
    filter_upwards [ht.eventually theta_eventual, eventually_ge_atTop (2 : ℕ)] with N hθ hN
    have hnr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hn : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      have h : N ≤ (N - 1) + (N - 1) := by omega
      have h' : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    have hm := mul_le_mul_of_nonneg_left (le_trans
      (mul_le_mul_of_nonneg_left hn (show 0 ≤ Real.log 2 / 4 by positivity)) hθ) (show 0 ≤ s / 2 by positivity)
    have hs' : a * N ≤ lowerAmplitude N := by
      have hh : a * N = (s / 2) * (Real.log 2 / 4 * ((N : ℝ) / 2)) := by unfold a; ring
      rw [hh]
      exact hm.trans (le_max_right _ _)
    calc
      _ = 2 * radius N * (a * N) ^ 2 := by
        unfold radius
        change _ = 2 * (s / (4 * Real.pi * (N : ℝ))) * (a * N) ^ 2
        field_simp
        ring
      _ ≤ 2 * radius N * lowerAmplitude N ^ 2 := by
        gcongr
        · unfold radius
          positivity
      _ ≤ _ := estimate N (by omega)
