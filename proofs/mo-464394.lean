import OMAStatements.S_mo_464394

open OMA.S_mo_464394
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
  constructor
  · intro A F approx c x h K hp hb
    let r := fun s : ℝ => approx s x - F x - c x * s ^ 2
    have hr : romberg approx h x - F x = (4 / 3) * r (h / 2) - (1 / 3) * r h := by
      unfold romberg r
      ring
    rw [hr]
    calc
      _ ≤ (4 / 3) * |r (h / 2)| + (1 / 3) * |r h| := by
        have htri : |(4 / 3) * r (h / 2) - (1 / 3) * r h| ≤
            |(4 / 3) * r (h / 2)| + |(1 / 3) * r h| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((4 / 3) * r (h / 2)) (-((1 / 3) * r h))
        simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 / 3 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num)] using
          htri
      _ ≤ (4 / 3) * (K * (h / 2) ^ 4) + (1 / 3) * (K * h ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb (h / 2) (by linarith) (by linarith))
          (by norm_num)) (mul_le_mul_of_nonneg_left (hb h hp le_rfl) (by norm_num))
      _ = _ := by ring
  · let approx := fun (h : ℝ) (x : ℝ × ℝ × ℝ) =>
      if x.1 = 0 then x.2.1 + x.2.2 else x.2.1 + x.2.2 + min (h ^ 2) (h ^ 4 / x.1 ^ 2)
    let G := fun x : ℝ × ℝ × ℝ => if x.1 = 0 then (0 : ℝ) else 1
    refine ⟨fun x => x.2.1 + x.2.2, approx, G, ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x.1 = 0 <;> simp [G, hx]
    · intro x h _
      by_cases hx : x.1 = 0
      · simp [approx, G, hx]
      · simp only [approx, G, hx, if_false, add_sub_cancel_left, abs_one, mul_one]
        rw [abs_of_nonneg (le_min (sq_nonneg _) (by positivity))]
        exact min_le_left _ _
    · intro x
      by_cases hx : x.1 = 0
      · exact ⟨0, 0, 1, zero_lt_one, fun h _ _ => by simp [approx, hx]⟩
      · refine ⟨0, 1 / x.1 ^ 2, |x.1|, abs_pos.mpr hx, ?_⟩
        intro h hh ha
        have hx₂ : 0 < x.1 ^ 2 := sq_pos_of_ne_zero hx
        have hs : h ^ 2 ≤ x.1 ^ 2 := by
          calc
            h ^ 2 ≤ |x.1| ^ 2 := by gcongr
            _ = x.1 ^ 2 := sq_abs _
        have hm : h ^ 4 / x.1 ^ 2 ≤ h ^ 2 := by
          apply (div_le_iff₀ hx₂).2
          calc
            h ^ 4 = h ^ 2 * h ^ 2 := by ring
            _ ≤ h ^ 2 * x.1 ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        simp only [approx, hx, if_false, min_eq_right hm, zero_mul, add_zero]
        ring
    · rintro ⟨K, δ, hd, ha⟩
      let h := min (δ / 2) (1 / (4 * (|K| + 1)))
      have hp : 0 < h := lt_min (by positivity) (by positivity)
      have hhδ : h < δ := (min_le_left _ _).trans_lt (by linarith)
      have hK : h ≤ 1 / (4 * (|K| + 1)) := min_le_right _ _
      have hp2 : h ≠ 0 := hp.ne'
      have h₁ : h ^ 4 / h ^ 2 = h ^ 2 := by field_simp
      have h₂ : (h / 2) ^ 4 / h ^ 2 = h ^ 2 / 16 := by field_simp; ring
      have h₃ : h ^ 2 / 16 ≤ (h / 2) ^ 2 := by nlinarith [sq_nonneg h]
      have hval : romberg approx h (h, 0, 0) = -h ^ 2 / 4 := by
        simp only [romberg, approx, hp2, if_false, add_zero, zero_add, h₁, h₂,
          min_self, min_eq_right h₃]
        ring
      have hb := ha (h, 0, 0) h hp hhδ
      simp only [hval, G, hp2, if_false, zero_add, sub_zero, abs_one, mul_one] at hb
      have hnp : -(h ^ 2) / 4 ≤ 0 := by nlinarith [sq_nonneg h]
      rw [show -h ^ 2 = -(h ^ 2) by ring, abs_of_nonpos hnp] at hb
      have hb' : 1 / 4 ≤ K * h ^ 2 := by
        apply (le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hp2))
        nlinarith only [hb]
      have hmul : h * (4 * (|K| + 1)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp hK
      have hle : K * h ≤ 1 / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hp.le]
      have hs : h < 1 := by nlinarith [mul_nonneg hp.le (abs_nonneg K)]
      have hf : K * h ^ 2 ≤ h / 4 := by
        calc
          K * h ^ 2 = (K * h) * h := by ring
          _ ≤ (1 / 4) * h := mul_le_mul_of_nonneg_right hle hp.le
          _ = _ := by ring
      linarith
