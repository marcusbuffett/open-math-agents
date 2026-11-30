import OMAStatements.S_mo_376033

open Set OMA.S_mo_376033

theorem OMA.solution : type_of% @OMA.S_mo_376033.main := by
  intro f hf hone
  refine ⟨⟨convex_Ioi 0, ?_⟩, by simp [perspectiveDual, hone], ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change 0 < x at hx
    change 0 < y at hy
    simp only [smul_eq_mul]
    let z := a * x + b * y
    have hz : 0 < z := by
      by_cases haz : a = 0
      · have hbp : 0 < b := by linarith
        simpa [z, haz] using mul_pos hbp hy
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) hx)
          (mul_nonneg hb hy.le)
    have hweights : a * x / z + b * y / z = 1 := by rw [← add_div]; exact div_self hz.ne'
    have harg : a * x / z * x⁻¹ + b * y / z * y⁻¹ = z⁻¹ := by
      have cancel (a x : ℝ) (hx : x ≠ 0) : a * x / z * x⁻¹ = a / z := by
        field_simp [hx, hz.ne']
      rw [cancel a x hx.ne', cancel b y hy.ne', ← add_div, hab, one_div]
    have hc := hf.2 (show x⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hx)
      (show y⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr hy)
      (div_nonneg (mul_nonneg ha hx.le) hz.le) (div_nonneg (mul_nonneg hb hy.le) hz.le) hweights
    simp only [smul_eq_mul] at hc
    rw [harg] at hc
    change z * f z⁻¹ ≤ a * (x * f x⁻¹) + b * (y * f y⁻¹)
    have hcancel (r s : ℝ) : z * (r / z * s) = r * s := by
      field_simp [hz.ne']
    simpa only [mul_add, hcancel, mul_assoc] using mul_le_mul_of_nonneg_left hc hz.le
  · intro t ht
    have ht' : t ≠ 0 := (show 0 < t from ht).ne'
    simp [perspectiveDual, ht']
  · intro u v
    constructor
    · intro h x hx
      have hi := h x⁻¹ (inv_pos.mpr hx)
      simp only [perspectiveDual, inv_inv] at hi
      have hx' := mul_le_mul_of_nonneg_left hi hx.le
      rw [mul_sub, ← mul_assoc, mul_comm x u, mul_assoc u x, mul_inv_cancel₀ hx.ne',
        mul_one, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at hx'
      linarith
    · intro h t ht
      have hi := h t⁻¹ (inv_pos.mpr ht)
      have ht' := mul_le_mul_of_nonneg_left hi ht.le
      rw [mul_sub, ← mul_assoc, mul_comm t (-v), mul_assoc (-v) t, mul_inv_cancel₀ ht.ne',
        mul_one] at ht'
      unfold perspectiveDual
      linarith
