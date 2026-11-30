import Mathlib

/-!
# Convergence of conditioned stochastic integral

Source: https://mathoverflow.net/questions/402690
Credit: @marcusbuffett

A deterministic continuous nondecreasing path gives a counterexample.
Its Stieltjes measure is carried by a Lebesgue-null set. The indicator
of that set has zero Brownian integral by the Itô isometry, while the
Stieltjes integral at time one is one. The terminal Brownian integral
is specified by the isometry identity, which suffices for the argument.
-/

namespace OMA.S_mo_402690

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def tube {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (X : StieltjesFunction ℝ) (ε : ℝ) : Set Ω :=
  {ω | ∀ t : ℝ≥0, t ≤ 1 → |B t ω - X t| ≤ ε}

theorem main :
    ∃ (X : StieltjesFunction ℝ) (f : ℝ → ℝ),
      Continuous X ∧ X 0 = 0 ∧ Measurable f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (f t)) ^ 2) = 0 ∧
      (∫ t in Set.Ioc (0 : ℝ) 1, f t ∂X.measure) = 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
        ∀ (Y : Ω → ℝ), AEMeasurable Y P →
          (∫⁻ ω, (ENNReal.ofReal |Y ω|) ^ 2 ∂P) =
            (∫⁻ t in Set.Ioc (0 : ℝ) 1, (ENNReal.ofReal (f t)) ^ 2) →
          ∀ ε : ℝ, P (tube B X ε) ≠ 0 →
            (ProbabilityTheory.cond P (tube B X ε)).map Y = Measure.dirac 0 := by
  sorry

end OMA.S_mo_402690
