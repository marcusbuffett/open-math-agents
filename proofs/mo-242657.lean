import OMAStatements.S_mo_242657
import Mathlib

open OMA.S_mo_242657

open Set TopologicalSpace
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_242657.main := by
  constructor
  · intro E _ _ _
    letI : ChartedSpace PUnit DiscreteReal := ChartedSpace.ofDiscreteTopology
    haveI : IsManifold 𝓘(ℝ, PUnit) ∞ DiscreteReal := IsManifold.of_discreteTopology ∞
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    intro h
    haveI : SecondCountableTopology DiscreteReal :=
      isQuotientMap_snd.secondCountableTopology (X := E × DiscreteReal) isOpenMap_snd
    have : Countable DiscreteReal := countable_of_Lindelof_of_discrete
    exact (not_countable (α := ℝ)) (inferInstanceAs (Countable DiscreteReal))
  · intro E M ι _ _ _ _ _ _ _ _ _ sep U ho hU
    obtain ⟨f, hf, hsub⟩ := BumpCovering.exists_isSubordinate_of_prop
      (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞) sep isClosed_univ U ho hU
    exact ⟨f.toSmoothPartitionOfUnity hf, hsub.toSmoothPartitionOfUnity hf⟩
