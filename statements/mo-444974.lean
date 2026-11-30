import Mathlib

/-!
# Is there a good notion of higher-rank archimedean norm?

Source: https://mathoverflow.net/questions/444974
Credit: @marcusbuffett
-/

namespace OMA.S_mo_444974

open scoped BigOperators

/-- Take values in a linearly ordered field and retain the ordinary triangle
inequality. Here an absolute value distinguishes two positive multiplicative
scales while still failing the ultrametric inequality. -/
theorem main :
    ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
      (v : AbsoluteValue K K) (x y : K),
      max (v 1) (v 1) < v (1 + 1) ∧ 1 < v x ∧ (∀ n : ℕ, v x ^ n < v y) := by
  sorry

end OMA.S_mo_444974
