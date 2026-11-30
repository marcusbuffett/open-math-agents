import OMAStatements.S_mo_139639

open OMA.S_mo_139639
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac
  dsimp only
  constructor
  · rintro ⟨x, y, h₁, h₂, h₃, h₄⟩
    have hlo : b₄ - b₁ < (x : ℝ) * (a - c) := by linarith
    have hhi : (x : ℝ) * (a - c) < b₃ - b₂ := by linarith
    have hxlow : min ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) < x := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hn | hp
      · exact (min_le_right _ _).trans_lt ((div_lt_iff_of_neg hn).2 hhi)
      · exact (min_le_left _ _).trans_lt ((div_lt_iff₀ hp).2 hlo)
    have hxhigh : (x : ℝ) < max ((b₄ - b₁) / (a - c)) ((b₃ - b₂) / (a - c)) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hac) with hn | hp
      · exact ((lt_div_iff_of_neg hn).2 hlo).trans_le (le_max_left _ _)
      · exact ((lt_div_iff₀ hp).2 hhi).trans_le (le_max_right _ _)
    refine ⟨x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have h := Int.floor_lt.mpr hxlow
      omega
    · have h := Int.lt_ceil.mpr hxhigh
      omega
    · have h := Int.floor_lt.mpr (max_lt h₂ h₄)
      have hy : ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 ≤ y := by omega
      exact (Int.cast_le.mpr hy).trans_lt (lt_min h₁ h₃)
  · rintro ⟨x, _, hy⟩
    have hlo : max (a * x + b₂) (c * x + b₄) <
        ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) := by
      simpa only [Int.cast_add, Int.cast_one] using
        Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    exact ⟨x, _, hy.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hlo,
      hy.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hlo⟩
