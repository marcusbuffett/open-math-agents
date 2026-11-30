import Mathlib

/-!
# Finding minimum of function using its Fourier transform

Source: https://mathoverflow.net/questions/421011
Credit: @marcusbuffett

Strict positivity of an integrable Fourier density does not ensure a minimum
exists. In every positive dimension the Gaussian density gives an everywhere
positive inverse transform whose value strictly decreases with radius.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_421011

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ n : ℕ, n ≠ 0 →
    ∃ ψ f : E n → ℝ, Integrable ψ ∧ (∀ k, 0 < ψ k) ∧
      (∀ x, (f x : ℂ) = ∫ k, (ψ k : ℂ) * Complex.exp (Complex.I * ⟪k, x⟫)) ∧
      ∀ x, ∃ y, f y < f x := by
  sorry

end OMA.S_mo_421011
