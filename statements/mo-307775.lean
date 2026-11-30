import Mathlib

/-!
# Must bounded, closed, smooth curves with long straights have sharp bends?

Source: https://mathoverflow.net/questions/307775
Credit: @marcusbuffett

The curve is parameterized by arc length. The integral counts the total
length where curvature is nonzero, allowing any number of straight segments.
-/

namespace OMA.S_mo_307775

open Set

noncomputable def curved (f g : ℝ → ℝ) : Set ℝ :=
  {t | deriv (deriv f) t ≠ 0 ∨ deriv (deriv g) t ≠ 0}

theorem main :
    ∀ (f g : ℝ → ℝ) (L C : ℝ), 0 < L → 0 ≤ C →
      ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      f L = f 0 → g L = g 0 → deriv f L = deriv f 0 → deriv g L = deriv g 0 →
      (∀ t ∈ Icc 0 L, f t ∈ Icc 0 1 ∧ g t ∈ Icc 0 1) →
      (∀ t ∈ Icc 0 L, deriv f t ^ 2 + deriv g t ^ 2 = 1) →
      (∀ t ∈ Icc 0 L, deriv (deriv f) t ^ 2 + deriv (deriv g) t ^ 2 ≤ C ^ 2) →
      L ≤ C * (∫ t in 0..L, (curved f g).indicator (fun _ => (1 : ℝ)) t) := by
  sorry

end OMA.S_mo_307775
