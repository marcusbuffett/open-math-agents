import Mathlib

/-!
# Ergodicity of differentiated processes

Source: https://mathoverflow.net/questions/303932
Credit: @marcusbuffett

Even for a deterministic smooth field taking values in a real plane, every
pair of parameter evaluations can have a unique invariant law and satisfy
the strong law while no probability law gives the strong law for the
differentiated pair. A deterministic time-homogeneous process is represented
by a measurable semiflow. A derivative of a function of one real variable
is represented by the value of its derivative linear map at one.
-/

namespace OMA.S_mo_303932

open MeasureTheory Filter Set
open scoped Topology

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

structure Evolution (path : ℝ → State) where
  step : ℝ → State → State
  measurableStep : ∀ t, Measurable (step t)
  initial : ∀ z, step 0 z = z
  composition : ∀ t u, 0 ≤ t → 0 ≤ u → ∀ z, step t (step u z) = step (t + u) z
  orbit : ∀ t, 0 ≤ t → step t (path 0) = path t

def Invariant {path : ℝ → State} (flow : Evolution path) (μ : Measure State) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t, 0 ≤ t → μ.map (flow.step t) = μ

def AverageLaw (path : ℝ → State) (μ : Measure State) : Prop :=
  ∀ F : State → ℝ, Measurable F → (∃ M, ∀ z, ‖F z‖ ≤ M) →
    Tendsto (fun t : ℝ => t⁻¹ * (∫ s in (0 : ℝ)..t, F (path s))) atTop
      (𝓝 (∫ z, F z ∂μ))

theorem main :
  ∃ X : ℝ × ℝ → ℝ × ℝ, Continuous X ∧
    (∀ t, ContDiff ℝ 1 (fun p => X (t, p))) ∧
    (∀ p q, ∃ flow : Evolution (fun t => (X (t, p), X (t, q))),
      ∃ μ : Measure State, Invariant flow μ ∧
        (∀ ν, Invariant flow ν → ν = μ) ∧
        AverageLaw (fun t => (X (t, p), X (t, q))) μ) ∧
    ∃ p, ¬ ∃ μ : Measure State, IsProbabilityMeasure μ ∧
      AverageLaw (fun t => (X (t, p), deriv (fun q => X (t, q)) p)) μ := by
  sorry

end OMA.S_mo_303932
