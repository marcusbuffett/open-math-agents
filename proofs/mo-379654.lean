import OMAStatements.S_mo_379654


open OMA.S_mo_379654

private theorem spanning_isTreeOn {V : Type} {T : SimpleGraph V} (h : T.IsTree) :
    IsTreeOn T Set.univ := by
  let := h.connected.nonempty
  exact ⟨Set.univ_nonempty, h.isAcyclic, fun _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩,
    fun u _ v _ => h.connected u v⟩

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V hV G hG hcover
  constructor
  · obtain ⟨m, T₁, T₂, T₃, S₁, S₂, S₃, h₁, h₂, h₃, hc, ht₁, ht₂, ht₃, hm⟩ := hcover
    obtain ⟨U₁, e₁, u₁, hu₁⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₁ ht₁.2.1
    obtain ⟨U₂, e₂, u₂, hu₂⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₂ ht₂.2.1
    obtain ⟨U₃, e₃, u₃, hu₃⟩ := hG.exists_isTree_le_of_le_of_isAcyclic h₃ ht₃.2.1
    refine ⟨U₁, U₂, U₃, Set.univ, Set.univ, Set.univ, u₁, u₂, u₃,
      hc.trans (sup_le_sup (sup_le_sup e₁ e₂) e₃), spanning_isTreeOn hu₁,
      spanning_isTreeOn hu₂, spanning_isTreeOn hu₃, ?_⟩
    simp only [Set.ncard_univ]
    omega
  · rintro m ⟨T₁, T₂, T₃, S₁, S₂, S₃, _, _, _, _, _, _, _, rfl⟩
    have e₁ := S₁.ncard_le_card
    have e₂ := S₂.ncard_le_card
    have e₃ := S₃.ncard_le_card
    omega
