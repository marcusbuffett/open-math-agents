import OMAStatements.S_mo_291705

open OMA.S_mo_291705

theorem OMA.solution : type_of% @OMA.S_mo_291705.main := by
  intro N hN hmod
  classical
  refine ⟨?_, fun k _ hk => if_pos hk, ?_⟩
  · intro x hx
    let pred := if x = 0 then N - 1 else x - 1
    have hpred : pred < N := by
      dsimp [pred]
      split <;> omega
    have hne : x ≠ pred := by
      dsimp [pred]
      split <;> omega
    have hrail :
        (Finset.range N).filter (fun a => a = x ∨ next N a = x) = {x, pred} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      by_cases hz : x = 0 <;> by_cases hlast : a + 1 < N <;>
        simp [next, pred, hz, hlast] <;> omega
    let start := if x % 4 < 2 then x else x - 2
    have hchord :
        (matchStarts N).filter (fun a => a = x ∨ a + 2 = x) = {start} := by
      ext a
      simp only [matchStarts, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      by_cases h : x % 4 < 2 <;> simp only [start, h, if_true, if_false] <;> omega
    rw [degree, hrail, hchord]
    simp [hne]
  · intro k hk
    have hrail :
        ((Finset.range N).filter (fun a => Crosses k a (next N a))).card ≤ 2 := by
      have hs : (Finset.range N).filter (fun a => Crosses k a (next N a)) ⊆ {k - 1, N - 1} := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha, hc⟩
        have haN := Finset.mem_range.mp ha
        unfold Crosses at hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hb : a + 1 < N <;> simp only [next, hb, if_true, if_false] at hc <;> omega
      exact (Finset.card_le_card hs).trans (by
        simpa using (Finset.card_insert_le (k - 1) {N - 1}))
    have hchord :
        ((matchStarts N).filter (fun a => Crosses k a (a + 2))).card ≤ 2 := by
      have hs : (matchStarts N).filter (fun a => Crosses k a (a + 2)) ⊆ {k - 2, k - 1} := by
        intro a ha
        have hc := (Finset.mem_filter.mp ha).2
        unfold Crosses at hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hs).trans (by
        simpa using (Finset.card_insert_le (k - 2) {k - 1}))
    exact Nat.add_le_add hrail hchord
