import Mathlib

/-!
# Relation between coefficients of expansions

Source: https://mathoverflow.net/questions/306041
Credit: @marcusbuffett

For a rational function with numerator P and denominator Q, multiply
both transformed polynomials by the same denominator power. This gives
two finite convolution identities for the Laurent coefficients, valid
at poles too. The degree bound on P and Q is a parameter in these
identities. Translations are included by setting a = d = 1 and c = 0.
-/

open Polynomial
open scoped LaurentSeries

namespace OMA.S_mo_306041

noncomputable def transform {F : Type} [Field F] (n : ℕ) (a b c d : F) (p : F[X]) : F[X] :=
  ∑ i ∈ p.support, C (p.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i)

noncomputable def convolution {F : Type} [Field F]
    (p : F[X]) (A : F⸨X⸩) (k : ℤ) : F :=
  ∑ i ∈ p.support, p.coeff i * A.coeff (k - (i : ℤ))

theorem main : ∀ (F : Type) [Field F] (f : RatFunc F) (a b c d : F),
    a * d - b * c ≠ 0 →
    ∀ n : ℕ, f.num.natDegree ≤ n → f.denom.natDegree ≤ n →
    ∀ A B : F⸨X⸩,
      let t : F⸨X⸩ := HahnSeries.single 1 1
      let z := (algebraMap F _ a * t + algebraMap F _ b) /
        (algebraMap F _ c * t + algebraMap F _ d)
      let P := transform n a b c d f.num
      let Q := transform n a b c d f.denom
      Q ≠ 0 ∧
        ((A = (f : F⸨X⸩) ∧ B = RatFunc.eval (algebraMap F _) z f) ↔
          (∀ k : ℤ, convolution f.denom A k =
            (algebraMap F[X] F⸨X⸩ f.num).coeff k) ∧
          (∀ k : ℤ, convolution Q B k = (algebraMap F[X] F⸨X⸩ P).coeff k)) := by
  sorry

end OMA.S_mo_306041
