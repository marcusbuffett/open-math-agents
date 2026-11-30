import Mathlib

/-!
# A result of the covering number

Source: https://mathoverflow.net/questions/392912
Credit: @marcusbuffett

The question asks about the stated implication for a uniformly bounded
family indexed by all of real d-space and having a common marginal law.
The modulus assumption bounds the expected supremum of the r-th powers.
Here the covering radius is measured in the L^r distance, with centers
in the family. The claimed exponent is d/v.
-/

namespace OMA.S_mo_392912

open MeasureTheory

abbrev Parameter (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def cost {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (r : ℝ) (f g : Ω → ℝ) : ℝ :=
  (∫ ω, |f ω - g ω| ^ r ∂μ) ^ (1 / r)

noncomputable def modulus {Ω : Type} (d : ℕ)
    (f : Parameter d → Ω → ℝ) (r δ : ℝ) (ω : Ω) : ℝ :=
  sSup {a | ∃ x y : Parameter d, ‖x - y‖ ≤ δ ∧ a = |f x ω - f y ω| ^ r}

theorem main :
  ∀ (d : ℕ) (r v : ℝ), 1 ≤ r → 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Parameter d → Ω → ℝ),
      (∀ x, Measurable (f x)) →
      (∀ x y, Measure.map (f x) μ = Measure.map (f y) μ) →
      (∃ B : ℝ, ∀ x ω, |f x ω| ≤ B) →
      (∀ δ > 0, (∫⁻ ω, ENNReal.ofReal (modulus d f r δ ω) ∂μ) ≤
        ENNReal.ofReal (δ ^ v)) →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ centers : Finset (Parameter d),
          (∀ x, ∃ y ∈ centers, cost μ r (f x) (f y) ≤ ε) ∧
          (centers.card : ℝ) ≤ C * (1 / ε) ^ ((d : ℝ) / v) := by
  sorry

end OMA.S_mo_392912
