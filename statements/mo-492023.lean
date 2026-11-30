import Mathlib

/-! Source: https://mathoverflow.net/questions/492023 -/

namespace OMA.S_mo_492023

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A monotone control is in the left-continuous convention, with constant prehistory. -/
def LeftControl (g : StieltjesFunction ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  Monotone f ∧
    (∀ t, ContinuousWithinAt f (Iic t) t) ∧
    (∀ t ≤ 0, f t = a) ∧
    (∀ t ≥ 0, Function.rightLim f t = g t)

/-- An initial left value is separate data for a monotone right-continuous control, and the corresponding Stieltjes measure records the initial right jump. -/
theorem main : ∀ (g : StieltjesFunction ℝ) (a : ℝ), a ≤ g 0 →
    ∃! f : ℝ → ℝ, LeftControl g a f ∧
      ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
        (∀ s t : ℝ, μ (Ico s t) = ENNReal.ofReal (f t - f s)) ∧
        μ {0} = ENNReal.ofReal (g 0 - a) := by sorry

end OMA.S_mo_492023
