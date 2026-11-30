import Mathlib

/-!
# finite type k-subalgebras of k[[t]]

Source: https://mathoverflow.net/questions/393087
Credit: @marcusbuffett

Without restrictions on the representation of the generators, coefficient
inspection cannot determine the Krull dimension. Already over the rationals
there is a two-generator subalgebra of dimension two such that every finite
coefficient truncation of the input agrees with a two-generator subalgebra
of dimension one. The first generator is the formal variable in both cases.
Thus a terminating procedure that only queries series coefficients cannot
compute the dimension on all inputs.
-/

namespace OMA.S_mo_393087

open scoped PowerSeries

noncomputable def generated (g : ℚ⟦X⟧) : Subalgebra ℚ ℚ⟦X⟧ :=
  Algebra.adjoin ℚ ({PowerSeries.X, g} : Set ℚ⟦X⟧)

theorem main :
  ∃ g : ℚ⟦X⟧, ringKrullDim (generated g) = 2 ∧
    ∀ N : ℕ, ∃ h : ℚ⟦X⟧, ringKrullDim (generated h) = 1 ∧
      ∀ n < N, PowerSeries.coeff n g = PowerSeries.coeff n h := by
  sorry

end OMA.S_mo_393087
