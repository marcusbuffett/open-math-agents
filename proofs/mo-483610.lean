import OMAStatements.S_mo_483610

open OMA.S_mo_483610 PowerSeries
open scoped PowerSeries

private theorem delay_coeff (r a b c d : ℝ) (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (delay r a b c d f) = symbol r a b c d n * coeff n f := by
  cases n with
  | zero =>
    simp only [delay, symbol, map_add, coeff_zero_X_mul, coeff_C_mul, coeff_rescale,
      Nat.cast_zero, pow_zero, Nat.zero_sub, mul_zero, mul_one, zero_add]
    ring
  | succ n =>
    simp only [delay, symbol, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_derivative,
      coeff_rescale, Nat.succ_sub_one, Nat.cast_succ]
    ring

private theorem euler_coeff (roots : List ℕ) (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (roots.foldr euler f) =
      (roots.map (fun (e : ℕ) => (n : ℝ) - (e : ℝ))).prod * coeff n f := by
  induction roots with
  | nil => simp
  | cons e roots ih =>
    have he (g : ℝ⟦X⟧) : coeff n (euler e g) = ((n : ℝ) - e) * coeff n g := by
      cases n with
      | zero => simp [euler]
      | succ n =>
        simp only [euler, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_derivative, Nat.cast_succ]
        ring
    simp only [List.foldr_cons, he, ih, List.map_cons, List.prod_cons, mul_assoc]

private theorem simpson_symbol (n : ℕ) :
    symbol (1 / 2) 1 2 (-5) 4 n = (n : ℝ) - 5 + 4 * ((n : ℝ) + 1) * (1 / 2) ^ n := by
  cases n with
  | zero => norm_num [symbol]
  | succ n =>
    simp only [symbol, Nat.succ_sub_one, pow_succ (1 / 2 : ℝ), Nat.cast_succ]
    ring

private theorem fourth (f : ℝ⟦X⟧) :
    (derivative ℝ)^[4] f = 0 ↔ ∀ n : ℕ, 4 ≤ n → coeff n f = 0 := by
  have he (m : ℕ) : coeff m ((derivative ℝ)^[4] f) =
      coeff (m + 4) f * (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, coeff_derivative,
      Nat.cast_add, Nat.cast_one]
    ring
  constructor
  · intro h n hn
    have hm := he (n - 4)
    rw [h, map_zero, Nat.sub_add_cancel hn] at hm
    have ha : (0 : ℝ) < (n - 4 : ℕ) + 4 := by positivity
    have hb : (0 : ℝ) < (n - 4 : ℕ) + 3 := by positivity
    have hc : (0 : ℝ) < (n - 4 : ℕ) + 2 := by positivity
    have hd : (0 : ℝ) < (n - 4 : ℕ) + 1 := by positivity
    symm at hm
    simpa only [mul_eq_zero, ha.ne', hb.ne', hc.ne', hd.ne', or_false] using hm
  · intro h
    apply PowerSeries.ext
    intro m
    rw [he, h (m + 4) (by omega), map_zero]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  constructor
  · intro r a b c d roots hroots f
    have h₀ (n : ℕ) : (roots.map (fun (e : ℕ) => (n : ℝ) - (e : ℝ))).prod = 0 ↔ n ∈ roots := by
      simp [sub_eq_zero]
    rw [PowerSeries.ext_iff, PowerSeries.ext_iff]
    simp only [delay_coeff, euler_coeff, map_zero, mul_eq_zero, hroots, h₀]
  · intro f c₀ hc₀
    rw [fourth, PowerSeries.ext_iff]
    simp only [map_add, delay_coeff, coeff_C, map_zero, simpson_symbol]
    constructor
    · intro h n hn
      have hnonzero : (n : ℝ) - 5 + 4 * ((n : ℝ) + 1) * (1 / 2) ^ n ≠ 0 := by
        rcases eq_or_lt_of_le hn with rfl | hn'
        · norm_num
        · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
          have hpos : 0 < 4 * ((n : ℝ) + 1) * (1 / 2) ^ n := by positivity
          linarith
      have hh := h n
      simp only [show n ≠ 0 by omega, if_false, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hnonzero
    · intro h n
      by_cases hn : 4 ≤ n
      · simp [h n hn, show n ≠ 0 by omega]
      · interval_cases n <;> norm_num [hc₀]
