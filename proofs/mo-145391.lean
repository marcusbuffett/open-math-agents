import OMAStatements.S_mo_145391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices hf hadj
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g, hg, hmem⟩
    let lift : G →g H :=
      ⟨g, fun {u v} h => hadj u v h (g u) (hmem u) (g v) (hmem v)⟩
    exact ⟨lift, hg, hmem, fun v => hf v (g v) (hmem v)⟩
  · rintro ⟨g, hg, hmem, _⟩
    exact ⟨g, hg, hmem⟩
