import OMAStatements.S_mo_244375

open OMA.S_mo_244375
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  constructor
  · intro C _ _ _ F _ _ _ _
    exact finitaryExtensive_of_preserves_and_reflects_isomorphism (F ⋙ FintypeCat.incl)
  · let G := Multiplicative (ZMod 2)
    let F := Action.forget FintypeCat.{0} G
    let X := Action.FintypeCat.ofMulAction G (FintypeCat.of G)
    refine ⟨Action FintypeCat G, inferInstance, inferInstance, inferInstance,
      F, inferInstance, inferInstance, inferInstance, X, ?_, ?_, ?_⟩
    · intro Y
      obtain ⟨ι, f, g, h, hc, hf⟩ := has_decomp_connected_components Y
      exact ⟨ι, hf, f, g, ⟨h⟩, hc⟩
    · exact FintypeCat.Action.isConnected_of_transitive G (FintypeCat.of G)
    · change 1 < Nat.card (ZMod 2)
      rw [Nat.card_eq_fintype_card, ZMod.card]
      decide
