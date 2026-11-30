import Mathlib

/-!
# Second Countability hypothesis for a Banach manifold

Source: https://mathoverflow.net/questions/242657
Credit: @marcusbuffett

A Hausdorff smooth manifold modeled on an infinite-dimensional Banach
space can fail to be second countable. An uncountable disjoint union of
copies of the model space is an example, realized here as a product with
an uncountable discrete space. Smooth Urysohn separation is a sufficient
alternative hypothesis for producing differentiable partitions of unity
on a paracompact normal smooth Banach manifold.
-/

namespace OMA.S_mo_242657

open Set TopologicalSpace
open scoped Manifold ContDiff

def DiscreteReal := ℝ

instance : TopologicalSpace DiscreteReal := ⊥
instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

def SmoothSeparation {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∀ s t : Set M, IsClosed s → IsClosed t → Disjoint s t →
    ∃ f : C(M, ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      EqOn f 0 s ∧ EqOn f 1 t ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ∃ c : ChartedSpace (ModelProd E PUnit) (E × DiscreteReal),
        letI := c
        T2Space (E × DiscreteReal) ∧
        IsManifold ((𝓘(ℝ, E)).prod 𝓘(ℝ, PUnit)) ∞ (E × DiscreteReal) ∧
        ¬ SecondCountableTopology (E × DiscreteReal)) ∧
    (∀ {E M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [NormalSpace M] [ParacompactSpace M],
      SmoothSeparation (E := E) (M := M) →
      ∀ U : ι → Set M, (∀ i, IsOpen (U i)) → (univ : Set M) ⊆ ⋃ i, U i →
        ∃ f : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M, f.IsSubordinate U) := by
  sorry

end OMA.S_mo_242657
