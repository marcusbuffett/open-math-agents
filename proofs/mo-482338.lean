import OMAStatements.S_mo_482338

open OMA.S_mo_482338 Filter
open scoped Topology

private theorem abs_sin_near_integer (x : ℝ) (q : ℕ) (a : ℤ) :
    |Real.sin (q * Real.pi * x)| = |Real.sin (Real.pi * ((q : ℝ) * x - a))| := by
  rw [show (q : ℝ) * Real.pi * x = Real.pi * ((q : ℝ) * x - a) + (a : ℝ) * Real.pi by ring,
    Real.sin_add_int_mul_pi, abs_mul, abs_zpow]
  simp

private theorem abs_scaled_error (x : ℝ) (q : ℕ) (a : ℤ) (hq : (0 : ℝ) < q) :
    |(q : ℝ) * x - a| = q * |x - (a : ℝ) / q| := by
  rw [show (q : ℝ) * x - a = q * (x - (a : ℝ) / q) by field_simp,
    abs_mul, abs_of_pos hq]

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  constructor
  · rintro ⟨c, hc, happrox⟩
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    refine (hs.mul_left (1 / (2 * c))).of_nonneg_of_le (fun _ => abs_nonneg _) fun q => ?_
    by_cases hq : q = 0
    · simp [hq, term]
    have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    let a := round ((q : ℝ) * x)
    have hm : |(q : ℝ) * x - a| ≤ 1 / 2 := abs_sub_round _
    have hsmall : |Real.pi * ((q : ℝ) * x - a)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
    have hsin := Real.mul_abs_le_abs_sin hsmall
    rw [abs_mul, abs_of_pos Real.pi_pos,
      show 2 / Real.pi * (Real.pi * |(q : ℝ) * x - a|) = 2 * |(q : ℝ) * x - a| by
        field_simp,
      ← abs_sin_near_integer] at hsin
    have hair := happrox q (Nat.pos_of_ne_zero hq) a
    have hb : 2 * c ≤ (q : ℝ) * |Real.sin (q * Real.pi * x)| := by
      have hm' := mul_le_mul_of_nonneg_left hsin hqR.le
      rw [abs_scaled_error x q a hqR] at hm'
      nlinarith [hair]
    have hden : (2 * c) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 * |Real.sin (q * Real.pi * x)| := by
      simpa only [mul_assoc, mul_left_comm, mul_comm, pow_succ] using
        mul_le_mul_of_nonneg_right hb (sq_nonneg (q : ℝ))
    rw [term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hqR _), one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos (by positivity) (pow_pos hqR _)) hden
  · intro hl hs
    have hlim := hs.tendsto_atTop_zero
    have hsmall : ∀ᶠ q : ℕ in atTop, |term x q| < 1 / Real.pi := by
      have hh := hlim.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / Real.pi by rw [abs_zero]; positivity))
      simpa using hh
    obtain ⟨q, ⟨a, _, ha⟩, hq, hqs⟩ :=
      ((hl.frequently_exists_num 5).and_eventually
        ((eventually_ge_atTop (1 : ℕ)).and hsmall)).exists
    have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hne : Real.sin (q * Real.pi * x) ≠ 0 := by
      intro he
      obtain ⟨b, hb⟩ := Real.sin_eq_zero_iff.mp he
      apply (irrational_iff_ne_rational x).mp hl.irrational b (q : ℤ) (by exact_mod_cast hqR.ne')
      rw [Int.cast_natCast]
      apply (eq_div_iff hqR.ne').2
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination -hb
    have hsin := Real.abs_sin_le_abs (x := Real.pi * ((q : ℝ) * x - a))
    rw [← abs_sin_near_integer, abs_mul, abs_of_pos Real.pi_pos, abs_scaled_error x q a hqR] at hsin
    have hden : (q : ℝ) ^ 3 * |Real.sin (q * Real.pi * x)| ≤ Real.pi := by
      calc
        _ ≤ (q : ℝ) ^ 3 * (Real.pi * (q * |x - (a : ℝ) / q|)) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        _ ≤ (q : ℝ) ^ 3 * (Real.pi * (q * (1 / (q : ℝ) ^ 5))) := by gcongr
        _ = Real.pi / (q : ℝ) := by field_simp
        _ ≤ Real.pi := (div_le_iff₀ hqR).2 (by nlinarith [Real.pi_pos])
    have hr := one_div_le_one_div_of_le (mul_pos (pow_pos hqR _)
      (abs_pos.mpr hne)) hden
    rw [term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hqR _)] at hqs
    exact (not_lt_of_ge hr) hqs
