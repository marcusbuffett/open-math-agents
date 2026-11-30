import OMAStatements.S_mo_349727
import Mathlib

open OMA.S_mo_349727

open Set

theorem OMA.solution : type_of% @OMA.S_mo_349727.main := by
  constructor
  · intro Cut Original _ _ glue hc hs hnon hcut
    apply hnon
    simpa [Set.image_univ, hs.range_eq] using hcut.image hc
  · intro Cut Double _ _ interior right copy₁ copy₂ seam hi hr hne hc₁ hc₂ hagree hseam
    have hconnected : IsConnected (interior ∪ right) :=
      hi.subset_closure Set.subset_union_left (Set.union_subset subset_closure hr)
    obtain ⟨x, hx⟩ := hne
    rw [hseam]
    apply (hconnected.image copy₁ hc₁.continuousOn).union _ (hconnected.image copy₂ hc₂.continuousOn)
    exact ⟨copy₁ x, ⟨x, Or.inr hx, rfl⟩, ⟨x, Or.inr hx, (hagree x hx).symm⟩⟩
