import Mathlib

/-!
# Can two random graphs be metrically embedded into one another?

Source: https://mathoverflow.net/questions/142181
Credit: @marcusbuffett

For binomial random graphs on the same vertex set, the identity map
satisfies both distance comparisons with constant 2 except on an event
of probability at most 2n²(1-p²)^(n-2). This bound tends to zero for
every fixed positive edge probability. Both graphs have finite graph
distances on the good event. Independence between the graphs is unnecessary.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_142181

def edgeEvent {Ω : Type} {n : ℕ} (G : Ω → SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    Set Ω := {ω | e ∈ (G ω).edgeSet}

def BinomialLaw {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (p : ℝ≥0∞) (G : Ω → SimpleGraph (Fin n)) : Prop :=
  (∀ e, MeasurableSet (edgeEvent G e)) ∧ iIndepSet (edgeEvent G) μ ∧
    ∀ e, ¬ e.IsDiag → μ (edgeEvent G e) = p

def GoodPair {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.edist u v ≤ 2 ∧ H.edist u v ≤ 2 ∧
    G.edist u v ≤ 2 * H.edist u v ∧ H.edist u v ≤ 2 * G.edist u v

theorem main : ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞)
    (G H : Ω → SimpleGraph (Fin n)),
    p ≤ 1 → BinomialLaw μ p G → BinomialLaw μ p H →
    μ {ω | ¬ GoodPair (G ω) (H ω)} ≤ 2 * (n : ℝ≥0∞) ^ 2 * (1 - p * p) ^ (n - 2) := by
  sorry

end OMA.S_mo_142181
