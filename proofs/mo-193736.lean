import OMAStatements.S_mo_193736
import Mathlib

open CategoryTheory CategoryTheory.Category OMA.S_mo_193736

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hOrb
  obtain ⟨u, hu, huUnique⟩ := hπ.2 Z τ hτ.1
  obtain ⟨v, hv, hvUnique⟩ := hτ.2 Y π hπ.1
  constructor
  · intro T hT x y
    constructor
    · intro hxy
      apply (hOrb T hT x y).mp
      rw [← hu, ← assoc, ← assoc, hxy]
    · rintro ⟨a, rfl, rfl⟩
      simp only [assoc, hπ.1]
  · have huv : u ≫ v = 𝟙 Y := by
      obtain ⟨w, _, hw⟩ := hπ.2 Y π hπ.1
      exact (hw _ (by change π ≫ (u ≫ v) = π; rw [← assoc, hu, hv])).trans (hw _ (comp_id π)).symm
    have hvu : v ≫ u = 𝟙 Z := by
      obtain ⟨w, _, hw⟩ := hτ.2 Z τ hτ.1
      exact (hw _ (by change τ ≫ (v ≫ u) = τ; rw [← assoc, hv, hu])).trans (hw _ (comp_id τ)).symm
    exact ⟨⟨u, v, huv, hvu⟩, hu, fun e he => Iso.ext (huUnique _ he)⟩
