import OMAStatements.S_mo_249457
import Mathlib

open OMA.S_mo_249457

open scoped Interval

private noncomputable def layer (n : ℕ) (x : ℝ) : ℝ :=
  ((1 - x) ^ (n + 1) - (1 - x) ^ ((n + 1) + (n + 1))) / ((n : ℝ) + 1)

private theorem layer_smooth (n : ℕ) : ContDiff ℝ ⊤ (layer n) := by
  unfold layer
  fun_prop

private theorem deriv_layer (n : ℕ) (x : ℝ) :
    deriv (layer n) x = -(1 - x) ^ n + 2 * (1 - x) ^ (n + n + 1) := by
  have hx : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
    exact (hasDerivAt_id' x).const_sub (1 : ℝ)
  have h := ((hx.pow (n + 1)).sub (hx.pow ((n + 1) + (n + 1)))).div_const
    ((n : ℝ) + 1)
  have hd := h.deriv
  change deriv (layer n) x = _ at hd
  rw [hd]
  rw [show (n + 1) + (n + 1) - 1 = n + n + 1 by omega]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have hh : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem pointwise (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    layer n x ^ 2 + deriv (layer n) x ^ 2 ≤ 10 * (1 - x) ^ n := by
  let a := 1 - x
  have ha : 0 ≤ a := sub_nonneg.mpr hx.2
  have ha' : a ≤ 1 := sub_le_self _ hx.1
  have ha0 : 0 ≤ a ^ n := pow_nonneg ha _
  have ha1 : a ^ n ≤ 1 := pow_le_one₀ ha ha'
  have hp : a ^ (n + 1) ≤ a ^ n := pow_le_pow_of_le_one ha ha' (by omega)
  have hps : a ^ ((n + 1) + (n + 1)) ≤ a ^ (n + 1) :=
    pow_le_pow_of_le_one ha ha' (by omega)
  have hq : a ^ (n + n + 1) ≤ a ^ n := pow_le_pow_of_le_one ha ha' (by omega)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have h0 : 0 ≤ layer n x := div_nonneg (sub_nonneg.mpr hps) (by positivity)
  have h1 : layer n x ≤ a ^ n := by
    apply (div_le_iff₀ (by positivity)).2
    change a ^ (n + 1) - a ^ ((n + 1) + (n + 1)) ≤ _
    nlinarith [pow_nonneg ha ((n + 1) + (n + 1)), mul_nonneg ha0 (sub_nonneg.mpr hn)]
  rw [deriv_layer]
  change layer n x ^ 2 + (-a ^ n + 2 * a ^ (n + n + 1)) ^ 2 ≤ 10 * a ^ n
  have hd : |-a ^ n + 2 * a ^ (n + n + 1)| ≤ 3 * a ^ n :=
    abs_le.mpr ⟨by linarith [pow_nonneg ha (n + n + 1)], by linarith⟩
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1), sq_le_sq' (show -a ^ n ≤ layer n x by
    linarith) h1, sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2]

private theorem layer_bound (n : ℕ) : sobolevSq (layer n) ≤ 10 / ((n : ℝ) + 1) := by
  have h1 : Continuous (fun x => layer n x ^ 2 + deriv (layer n) x ^ 2) := by
    simp_rw [deriv_layer]
    unfold layer
    fun_prop
  have h2 : Continuous (fun x : ℝ => 10 * (1 - x) ^ n) := by fun_prop
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, 10 * (1 - x) ^ n :=
      intervalIntegral.integral_mono_on zero_le_one (h1.intervalIntegrable _ _)
        (h2.intervalIntegrable _ _) (fun _ hx => pointwise n hx)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => x ^ n), sub_self, sub_zero, integral_pow]
      simp [div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * max C 0)
  have h := hC (layer n) (layer_smooth n) (by simp [layer]) (by simp [layer])
  have h0 : 0 ≤ sobolevSq (layer n) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity)
  have h' := mul_le_mul_of_nonneg_left (layer_bound n) (le_max_right C 0)
  have h'' : C * sobolevSq (layer n) ≤ max C 0 * sobolevSq (layer n) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) h0
  have hlt : max C 0 * (10 / ((n : ℝ) + 1)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  rw [deriv_layer n 0] at h
  simp only [sub_zero, one_pow] at h
  norm_num at h
  linarith [sq_nonneg (deriv (layer n) 1)]
