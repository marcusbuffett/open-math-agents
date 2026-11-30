import Mathlib

/-!
# Fourier coefficients of positive polynomials

Source: https://mathoverflow.net/questions/209606
Credit: @marcusbuffett

For a normalized nonnegative polynomial on the unit sphere, let s_i
be an orthonormal basis of one spherical-harmonic degree and let c_i
be its Fourier coefficients there. A joint bound on the squared
coefficient norm is any upper bound for the diagonal of the reproducing
kernel, the sum of the squares of all s_i at one point. The same bound
controls the squared value of the whole degree component at each point,
after multiplication by the kernel diagonal at that point. The estimate
holds for any continuous density and any finite continuous orthonormal family.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_209606

noncomputable def fourierCoeff {S : Type} [MeasurableSpace S] (μ : Measure S)
    (p s : S → ℝ) : ℝ :=
  ∫ x, p x * s x ∂μ

theorem main : ∀ (S : Type) [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (m : ℕ) (p : C(S, ℝ)) (s : Fin m → C(S, ℝ)),
    (∀ x, 0 ≤ p x) → (∫ x, p x ∂μ) = 1 →
    (∀ i j, (∫ x, s i x * s j x ∂μ) = if i = j then 1 else 0) →
    ∀ B : ℝ, (∀ x, ∑ i, (s i x) ^ 2 ≤ B) →
      (∑ i, (fourierCoeff μ p (s i)) ^ 2 ≤ B) ∧
      ∀ x, (∑ i, fourierCoeff μ p (s i) * s i x) ^ 2 ≤ B * ∑ i, (s i x) ^ 2 := by
  sorry

end OMA.S_mo_209606
