import Mathlib

/-!
# Variations on Gauss' trick

Source: https://mathoverflow.net/questions/376074
Credit: @marcusbuffett
-/

namespace OMA.S_mo_376074

open scoped BigOperators

open MeasureTheory
open scoped unitInterval

/-- The squared radius for the uniform measure on the unit cube. -/
noncomputable def squaredRadiusLaw (n : ℕ) : Measure ℝ :=
  Measure.map (fun x : Fin n → I => ∑ i, (x i : ℝ) ^ 2) volume

/-- Expanding the Laplace-transform integrand at zero gives every moment of
the squared radius as a finite rational sum. -/
theorem main : ∀ (n k : ℕ),
    ∫ r : ℝ, r ^ k ∂squaredRadiusLaw n =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        (Nat.multinomial Finset.univ a : ℝ) *
          ∏ i, (1 / (2 * (a i : ℝ) + 1)) := by
  sorry

end OMA.S_mo_376074
