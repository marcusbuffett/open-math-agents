import Mathlib

/-!
# How to compare pathwise convergence and convergence in probability

Source: https://mathoverflow.net/questions/371759
Credit: @marcusbuffett
-/

namespace OMA.S_mo_371759

open scoped BigOperators

open Filter MeasureTheory
open scoped Topology

/-- For solution approximations in a metric space, pathwise convergence
almost surely implies convergence in probability. Convergence in probability
amounts to almost-sure convergence along a further subsequence of every
subsequence. Full pathwise convergence is strictly stronger, already for
real-valued random variables. -/
theorem main :
    (∀ {Ω E : Type} [MeasurableSpace Ω] [MetricSpace E]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → E) (Y : Ω → E),
      (∀ n, AEStronglyMeasurable (X n) μ) →
      ((∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) →
        TendstoInMeasure μ X atTop Y) ∧
      (TendstoInMeasure μ X atTop Y ↔
        ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
          ∀ᵐ ω ∂μ, Tendsto (fun n => X (k (l n)) ω) atTop (𝓝 (Y ω)))) ∧
    (∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ ∃ X : ℕ → ℝ → ℝ,
      (∀ n, Measurable (X n)) ∧ TendstoInMeasure μ X atTop (fun _ => 0) ∧
      ¬ (∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_371759
