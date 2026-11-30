import Mathlib

/-!
# An estimation for holomorphic functions in the unit disc

Source: https://mathoverflow.net/questions/262767
Credit: @marcusbuffett

The disk integral in the proposed estimate uses planar Lebesgue measure.
The holomorphic function is defined on a domain containing the unit
disk and its translate by the evaluation point, so that the translated
arguments are in its domain. The estimate is refuted even by an entire
affine function.
-/

namespace OMA.S_mo_262767

open MeasureTheory

theorem main :
  ∀ (Ω : Set ℂ), IsOpen Ω → Metric.ball (0 : ℂ) 1 ⊆ Ω →
    ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f Ω →
      ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < 1 → Metric.ball ζ 1 ⊆ Ω →
        ‖f ζ‖ ≤ (1 - ‖ζ‖ ^ 2) * ‖f (2 * ζ)‖ +
          (‖ζ‖ / Real.pi) * ∫ z in Metric.ball (0 : ℂ) 1, ‖f (z + ζ)‖ := by
  sorry

end OMA.S_mo_262767
