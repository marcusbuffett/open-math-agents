import OMAStatements.S_mo_79198

open SimpleGraph OMA.S_mo_79198

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  let _ := Fintype.ofFinite G.edgeSet
  unfold minStretch
  apply le_csInf
  · obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hle, hT, rfl⟩
  · rintro _ ⟨T, hle, hT, rfl⟩
    let _ := Fintype.ofFinite T.edgeSet
    have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hle
    have hcard : T.edgeFinset.card = Fintype.card V - 1 := by
      have := hT.card_edgeFinset
      omega
    have htree : ∑ e ∈ T.edgeFinset, edgeDistance T e = T.edgeFinset.card := by
      trans ∑ _e ∈ T.edgeFinset, (1 : ℕ)
      · apply Finset.sum_congr rfl
        intro e he
        revert he
        induction e using Sym2.ind with
        | h u v =>
          intro he
          exact dist_eq_one_iff_adj.mpr (by simpa using he)
      · simp
    have hextra :
        (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
          ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
      calc
        _ = ∑ _e ∈ G.edgeFinset \ T.edgeFinset, (G.girth - 1) := by
          simp only [Finset.sum_const_nat, Nat.mul_comm]
        _ ≤ _ := ?_
      apply Finset.sum_le_sum
      intro e he
      revert he
      induction e using Sym2.ind with
      | h u v =>
        intro he
        have hEdge : G.Adj u v := by simpa using (Finset.mem_sdiff.mp he).1
        have hNot : s(u, v) ∉ T.edgeSet := by simpa using (Finset.mem_sdiff.mp he).2
        obtain ⟨p, hp, hl⟩ := hT.connected.exists_path_of_dist v u
        have hCycle : (SimpleGraph.Walk.cons hEdge (p.mapLe hle)).IsCycle := by
          apply (SimpleGraph.Walk.cons_isCycle_iff _ _).2
          rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
          exact ⟨hp.mapLe hle, fun hm => hNot (p.edges_subset_edgeSet hm)⟩
        have hGirth := G.girth_le_length hCycle
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe, hl, SimpleGraph.dist_comm (G := T) (u := v) (v := u)] at hGirth
        change G.girth - 1 ≤ T.dist u v
        omega
    have hsplit := Finset.sum_sdiff hsub (f := edgeDistance T)
    have hsize := Finset.card_sdiff_of_subset hsub
    have hgcard : G.edgeFinset.card = Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, edgeFinset, Set.toFinset_card]
    rw [hsize, hcard, hgcard] at hextra
    rw [← hsplit, htree, hcard, add_comm]
    exact Nat.add_le_add_right hextra _
