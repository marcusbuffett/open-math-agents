import OMAStatements.S_mo_425608

open MeasureTheory
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_425608.main := by
  intro M E _ _ _ μ H f gradH gradf p σ η hp hσ hσ' hη hH hf hcap A B R hA hB hR
  have hpoint (x : M) : R x ≤ 4 * η * A x + η⁻¹ * B x := by
    by_cases hz : f x = 0
    · have hp' : p - 1 ≠ 0 := by linarith
      simp only [A, B, R, hz, Real.zero_rpow hp', mul_zero, zero_div, zero_mul, zero_add]
      positivity
    have hpos := lt_of_le_of_ne (hf x) (Ne.symm hz)
    let a := f x ^ (p - 1) / H x ^ (2 - σ);
    let b := f x ^ (p - 2);
    let c := f x ^ (p - 1) / H x;
    have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos (hH x) _)
    have hb : 0 < b := Real.rpow_pos_of_pos hpos _
    have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hpos _) (hH x)
    have hc' : c ^ 2 = a * b * (f x / H x ^ σ) := by
      dsimp [a, b, c]
      have hf' : f x ^ (p - 2) * f x = f x ^ (p - 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (f x)]
        rw [← Real.rpow_add hpos]
        congr 1
        ring
      have hH' : H x ^ (2 - σ) * H x ^ σ = H x ^ (2 : ℕ) := by
        rw [← Real.rpow_add (hH x), sub_add_cancel, ← Real.rpow_natCast]
        norm_num
      rw [div_pow]
      calc
        _ = (f x ^ (p - 1) * (f x ^ (p - 2) * f x)) /
            (H x ^ (2 - σ) * H x ^ σ) := by rw [hf', hH', sq]
        _ = _ := by ring
    have hc'' : c ^ 2 ≤ a * b := by
      rw [hc']
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (Real.rpow_pos_of_pos (hH x) _)).2 (hcap x))
    have hcs := real_inner_le_norm (gradf x) (gradH x)
    have hYoung : 4 * c * (‖gradf x‖ * ‖gradH x‖) ≤
        4 * η * (a * ‖gradH x‖ ^ 2) + η⁻¹ * (b * ‖gradf x‖ ^ 2) := by
      have hd : 0 < η * a := mul_pos hη ha
      have hs := sq_nonneg (2 * (η * a) * ‖gradH x‖ - c * ‖gradf x‖)
      have ht := mul_le_mul_of_nonneg_right hc'' (sq_nonneg ‖gradf x‖)
      apply (mul_le_mul_iff_right₀ hd).mp
      rw [mul_add]
      have hinv : (η * a) * (η⁻¹ * (b * ‖gradf x‖ ^ 2)) = a * b * ‖gradf x‖ ^ 2 := by
        field_simp [hη.ne']
      rw [hinv]
      nlinarith only [hs, ht]
    calc
      R x = 4 * c * (inner ℝ (gradf x) (gradH x)) := by dsimp [R, c]; ring
      _ ≤ 4 * c * (‖gradf x‖ * ‖gradH x‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ _ := hYoung
  calc
    _ ≤ (∫ x, (4 * η * A x + η⁻¹ * B x) ∂μ) :=
      integral_mono hR ((hA.const_mul _).add (hB.const_mul _)) hpoint
    _ = _ := by rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul,
      integral_const_mul]
