import OMAStatements.S_mo_484780

open OMA.S_mo_484780

private theorem positivePart_eq (x : ℝ) : positivePart x = max x 0 := by
  rw [positivePart, Real.sqrt_sq_eq_abs]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

private theorem shiftOne (digits : ℕ → Fin 8) :
    8 * Real.ofDigits digits = (digits 0).val + Real.ofDigits (fun i => digits (i + 1)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits digits 1]
  simp [Real.ofDigitsTerm, mul_add]
  ring

private theorem shiftDigits (digits : ℕ → Fin 8) (n : ℕ) :
    ∃ m : ℕ, (8 : ℝ) ^ n * Real.ofDigits digits =
      m + Real.ofDigits (fun i => digits (i + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨8 * m + (digits n).val, ?_⟩
    rw [pow_succ', mul_assoc, hm, mul_add, shiftOne]
    push_cast
    simp [Nat.add_comm, Nat.add_left_comm, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  classical
  let digits (n : ℕ) : Fin 8 := if n.Prime then 5 else 1
  refine ⟨Real.ofDigits digits, ?_⟩
  intro z
  rw [primeZero, positivePart_eq, positivePart_eq]
  by_cases hz : 0 ≤ z
  · have hzcast : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [max_eq_right (neg_nonpos.mpr hzcast), add_zero, max_eq_right_iff]
    simp only [hz, true_and]
    let n := z.toNat
    have hzn : (z : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz).symm
    rw [hzn, Real.rpow_natCast]
    obtain ⟨m, hm⟩ := shiftDigits digits n
    let r := Real.ofDigits (fun i => digits (i + n))
    have hr : 8 * r = (digits n).val + Real.ofDigits (fun i => digits (i + 1 + n)) :=
      by simpa only [Nat.zero_add] using shiftOne (fun i => digits (i + n))
    have htail0 := Real.ofDigits_nonneg (fun i => digits (i + 1 + n))
    have htail1 := Real.ofDigits_le_one (fun i => digits (i + 1 + n))
    have hs :
        Real.sin (2 * Real.pi * 8 ^ n * Real.ofDigits digits) =
          Real.sin (2 * Real.pi * r) := by
      rw [mul_assoc, hm]
      convert Real.sin_add_nat_mul_two_pi (2 * Real.pi * r) m using 2; ring
    rw [hs]
    change Real.sin (2 * Real.pi * r) ≤ 0 ↔ n.Prime
    by_cases hp : n.Prime
    · simp [digits, hp] at hr
      have hr0 : 1 / 2 < r := by linarith
      have hr1 : r < 1 := by linarith
      have hpos : 0 < 2 * Real.pi * r - Real.pi := by nlinarith [Real.pi_pos]
      have hlt : 2 * Real.pi * r - Real.pi < Real.pi := by nlinarith [Real.pi_pos]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_sub_pi] at hsin
      simp [hp, le_of_lt (neg_pos.mp hsin)]
    · simp [digits, hp] at hr
      have hr0 : 0 < r := by linarith
      have hr1 : r < 1 / 2 := by linarith
      have hpos : 0 < 2 * Real.pi * r := by positivity
      have hlt : 2 * Real.pi * r < Real.pi := by nlinarith [Real.pi_pos]
      simp [hp, not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)]
  · have hzcast : (z : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hz
    rw [max_eq_left (neg_pos.mpr hzcast).le]
    simp only [hz, false_and, iff_false]
    exact ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right _ _) (neg_pos.mpr hzcast))
