import Mathlib

/-!
# On Clenshaw's summation formula

Source: https://mathoverflow.net/questions/35005
Credit: @marcusbuffett

Use constant recurrence coefficients 5/2 and -1 and the minimal
solution F(k) = (1/2)^k. Only the last input coefficient is nonzero,
with value 1. Y lists the backward recurrence values from that
coefficient toward the start. The relative perturbation is applied
to the computed y₁, with all other operations exact.
-/

namespace OMA.S_mo_35005

def Y : ℕ → ℚ
  | 0 => 1
  | 1 => 5 / 2
  | n + 2 => (5 / 2) * Y (n + 1) - Y n

def result (n : ℕ) (δ : ℚ) : ℚ := (1 + δ) * Y (n + 1) / 2 - Y n

theorem main :
    (∀ k : ℕ, (1 / 2 : ℚ) ^ (k + 2) =
      (5 / 2) * (1 / 2) ^ (k + 1) - (1 / 2) ^ k) ∧
    (∀ n : ℕ, result n 0 = (1 / 2 : ℚ) ^ (n + 2)) ∧
    (∀ (n : ℕ) (δ : ℚ), 0 ≤ δ →
      δ * 4 ^ (n + 1) ≤ |result n δ - result n 0| / |result n 0|) := by
  sorry

end OMA.S_mo_35005
