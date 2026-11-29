import Mathlib

open PowerSeries
open scoped BigOperators

namespace OMA.S_arxiv_1912_01126

noncomputable def reciprocalOneSubX (K : Type) [CommRing K] : PowerSeries K :=
  (invOneSubPow K 1).val

/-- Proposition 17 of Paul Barry, *Riordan arrays, the A-matrix, and Somos 4
sequences* (https://arxiv.org/abs/1912.01126). The binomial transform of
the coefficients of (u/x) satisfies the transformed quadratic equation.
Both equations are written after multiplication by (x). -/
theorem main :
    ∀ (K : Type) [CommRing K] (a b c : K) (u : PowerSeries K),
      constantCoeff u = 0 →
      u = X * (1 + C a * u + C b * u ^ 2) + C c * u ^ 2 →
      ∃ v : PowerSeries K, constantCoeff v = 0 ∧
        (∀ n, coeff (n + 1) v =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * coeff (k + 1) u) ∧
        v = X * reciprocalOneSubX K * (1 + C a * v + C b * v ^ 2) + C c * v ^ 2 := by
  sorry

end OMA.S_arxiv_1912_01126
