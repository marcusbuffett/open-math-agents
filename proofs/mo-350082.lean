import OMAStatements.S_mo_350082


open OMA.S_mo_350082

private theorem mem_candidates {n : ℕ} (l : List (Fin n)) :
    l ∈ candidates n l.length := by
  induction l with
  | nil => simp [candidates]
  | cons a l ih =>
    simp only [List.length_cons, candidates, List.mem_flatMap, List.mem_map]
    exact ⟨l, ih, a, List.mem_finRange _, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W hW hEq n G hAdj w s target
  dsimp only
  intro l
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr ?_, mem_candidates l⟩, h⟩
    have hle := h.2.1.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at hle
    omega
