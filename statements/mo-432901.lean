import Mathlib

/-!
# On bounded solutions of a given fourth-order linear ODE

Source: https://mathoverflow.net/questions/432901
Credit: @marcusbuffett

The stated hypotheses alone permit a second, linearly independent,
bounded solution with nonzero value at zero. Take the profile
sech²(x) and parameters C₂ = 20, C₄ = 1, α = -60, k₁ = 64, k₃ = 120.
The far-field characteristic polynomial has roots -4, -2, 2, 4.
-/

namespace OMA.S_mo_432901

def Solves (C₂ C₄ α k₁ k₃ : ℝ) (φ v : ℝ → ℝ) : Prop :=
  (∀ j < 4, Differentiable ℝ ((deriv^[j]) v)) ∧
  ∀ x, (deriv^[4]) v x + (-C₂ - 2 * α * φ x) / C₄ * (deriv^[2]) v x +
    (4 * α * deriv φ x) / C₄ * deriv v x +
    (k₁ + 3 * k₃ * φ x ^ 2 - 2 * α * (deriv^[2]) φ x) / C₄ * v x = 0

def Bounded (f : ℝ → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c

theorem main :
    let φ : ℝ → ℝ := fun x => (Real.cosh x)⁻¹ ^ 2
    Bounded (deriv φ) ∧ Solves 20 1 (-60) 64 120 φ (deriv φ) ∧
      ∃ w : ℝ → ℝ, Bounded w ∧ Solves 20 1 (-60) 64 120 φ w ∧
        (∀ c : ℝ, w ≠ fun x => c * deriv φ x) ∧ w 0 ≠ 0 := by
  sorry

end OMA.S_mo_432901
