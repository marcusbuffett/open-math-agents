import OMAStatements.S_mo_422019

open OMA.S_mo_422019
open scoped BigOperators

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  let W : MorphismProperty C := fun _ _ f =>
    ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → V f
  refine ⟨W, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X V hV _ _
    exact hV.1 X
  · intro X₀ X₁ X₂ X₃ f g h hfg hgh
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro V hV h₁ h₂
    all_goals
      have hVfg := hfg V hV h₁ h₂
      have hVgh := hgh V hV h₁ h₂
      exact (by
        obtain ⟨hVf, hVg, hVh, hVfgh⟩ := hV.2 f g h hVfg hVgh
        assumption)
  · intro X Y f hf V _ h₁ _
    exact h₁ _ hf
  · intro X Y f hf V _ _ h₂
    exact h₂ _ hf
  · intro V hV h₁ h₂ X Y f hf
    exact hf V hV h₁ h₂
