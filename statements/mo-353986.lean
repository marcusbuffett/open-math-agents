import Mathlib

/-!
# Is the switch automorphism inner for continuous-trace $C^*$-algebras?

Source: https://mathoverflow.net/questions/353986
Credit: @marcusbuffett

For the one-point spectrum take the compact operators on ℓ²(ℕ).
In the tensor square, the Hilbert space is ℓ²(ℕ × ℕ), and the algebra is
the compact operators on that space. The switch is implemented by swapping
the two coordinates, a unitary in the multiplier algebra. No operator
in the compact algebra is invertible, even in the multiplier algebra.
-/

open scoped lp

namespace OMA.S_mo_353986

noncomputable abbrev H := lp (fun _ : ℕ × ℕ => ℂ) 2

theorem main :
    (∃ U : H ≃ₗᵢ[ℂ] H, ∀ (x : H) (i j : ℕ), (U x) (i, j) = x (j, i)) ∧
    ∀ g : H →L[ℂ] H, IsCompactOperator g →
      ¬ ∃ h : H →L[ℂ] H, g.comp h = ContinuousLinearMap.id ℂ H := by
  sorry

end OMA.S_mo_353986
