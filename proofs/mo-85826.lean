import OMAStatements.S_mo_85826


open OMA.S_mo_85826

private def between {n : ℕ} (s : Finset (ZMod n)) :
    Sum (ZMod n) (ZMod n) → Sum (ZMod n) (ZMod n) → Prop
  | .inl u, .inr v => v - u ∈ s
  | _, _ => False

private def regular {n : ℕ} (s : Finset (ZMod n)) :
    SimpleGraph (Sum (ZMod n) (ZMod n)) :=
  SimpleGraph.fromRel (between s)

private theorem degree_regular {n : ℕ} [NeZero n] (s : Finset (ZMod n)) (v : Sum (ZMod n) (ZMod n)) :
    degreeOf (regular s) v = s.card := by
  classical
  rcases v with u | v
  · have adj (w : ZMod n) : (regular s).Adj (.inl u) (.inr w) ↔ w - u ∈ s := by
      simp [regular, SimpleGraph.fromRel_adj, between]
    let e : s ≃ (regular s).neighborSet (.inl u) :=
      Equiv.ofBijective (fun w => ⟨.inr (w + u), (adj _).mpr (by simp [w.property])⟩) (by
        constructor
        · intro x y h
          have hxy := congrArg Subtype.val h
          apply Subtype.ext
          exact add_right_cancel (Sum.inr.inj hxy)
        · rintro ⟨w | w, hw⟩
          · simp [SimpleGraph.mem_neighborSet, regular, SimpleGraph.fromRel_adj, between] at hw
          · refine ⟨⟨w - u, (adj w).mp hw⟩, ?_⟩
            apply Subtype.ext
            simp)
    rw [degreeOf, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  · have adj (w : ZMod n) : (regular s).Adj (.inr v) (.inl w) ↔ v - w ∈ s := by
      simp [regular, SimpleGraph.fromRel_adj, between]
    let e : s ≃ (regular s).neighborSet (.inr v) :=
      Equiv.ofBijective (fun w => ⟨.inl (v - w), (adj _).mpr (by simp [w.property])⟩) (by
        constructor
        · intro x y h
          have hxy := congrArg Subtype.val h
          apply Subtype.ext
          have hsub : v - x.val = v - y.val := Sum.inl.inj hxy
          simpa using congrArg (fun t => v - t) hsub
        · rintro ⟨w | w, hw⟩
          · refine ⟨⟨v - w, (adj w).mp hw⟩, ?_⟩
            apply Subtype.ext
            simp
          · simp [SimpleGraph.mem_neighborSet, regular, SimpleGraph.fromRel_adj, between] at hw)
    rw [degreeOf, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  classical
  intro n hn p
  have hs (k : Fin (n + 1)) : ∃ s : Finset (ZMod n), s.card = k.val := by
    have hk : k.val ≤ (Finset.univ : Finset (ZMod n)).card := by
      rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨s, _, h⟩ := Finset.exists_subset_card_eq hk
    exact ⟨s, h⟩
  choose s hs using hs
  refine ⟨p.map (regular ∘ s), fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext k
  exact (degree_regular (s k) v).trans (hs k)
