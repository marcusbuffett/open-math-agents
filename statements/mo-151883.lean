import Mathlib

/-! Source: https://mathoverflow.net/questions/151883 -/

namespace OMA.S_mo_151883

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The ambient real Hilbert sequence space. -/
noncomputable abbrev HilbertSequences := lp (fun _ : ℕ => ℝ) 2

noncomputable scoped instance : MeasurableSpace HilbertSequences := borel _

noncomputable scoped instance : BorelSpace HilbertSequences := ⟨rfl⟩

/-- A Cameron–Martin direction, expressed by equivalence under translation. -/
def CMRanges {E : Type} [Add E] [MeasurableSpace E] (μ : Measure E) (x : E) : Prop :=
  μ.map (fun y => x + y) ≪ μ ∧ μ ≪ μ.map (fun y => x + y)

/-- Every separable Banach Gaussian embeds densely in a Hilbert space as a Gaussian law carried by the original Banach space, with exactly the same Cameron–Martin directions. -/
theorem main : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B] (Q : Measure B),
    IsGaussian Q →
    (∀ L : B →L[ℝ] ℝ, ∫ x, L x ∂Q = 0) →
    ∃ (G : Submodule ℝ HilbertSequences) (j : B →L[ℝ] G),
      IsClosed (G : Set HilbertSequences) ∧ Function.Injective j ∧ DenseRange j ∧
      ∃ W : Measure G, IsGaussian W ∧
        (∀ L : G →L[ℝ] ℝ, ∫ x, L x ∂W = 0) ∧
        MeasurableSet (Set.range j) ∧ W (Set.range j) = 1 ∧
        (∀ S : Set B, MeasurableSet S → W (j '' S) = Q S) ∧
        j '' {x | CMRanges Q x} = {y | CMRanges W y} := by sorry

end OMA.S_mo_151883
