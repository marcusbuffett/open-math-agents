import Mathlib

/-!
# Does the cotangent complex commute with coequalisers?

Source: https://mathoverflow.net/questions/138146
Credit: @marcusbuffett

For ordinary coequalisers, the answer is no. The evaluations at 0 and 2
from ℤ[X] to ℤ have coequaliser ℤ/(2). Both source cotangent complexes
are concentrated in degree zero, while the target has nonzero first
cotangent homology. The obstruction applies with the two input complexes
viewed over the base or after extension of scalars to the target.
-/

namespace OMA.S_mo_138146

abbrev I : Ideal ℤ := Ideal.span ({2} : Set ℤ)

theorem main :
    (∀ (D : Type) [CommRing D] [Algebra ℤ D] (f : ℤ →ₐ[ℤ] D),
      f.comp (Polynomial.aeval (0 : ℤ)) = f.comp (Polynomial.aeval (2 : ℤ)) ↔
      ∃! g : (ℤ ⧸ I) →ₐ[ℤ] D, g.comp (Ideal.Quotient.mkₐ ℤ I) = f) ∧
    Subsingleton (Algebra.H1Cotangent ℤ (Polynomial ℤ)) ∧
    Subsingleton (Algebra.H1Cotangent ℤ ℤ) ∧
    Nontrivial (Algebra.H1Cotangent ℤ (ℤ ⧸ I)) := by
  sorry

end OMA.S_mo_138146
