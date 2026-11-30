import OMAStatements.S_mo_406065

open Set OMA.S_mo_406065

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hC hclosed hconv _ hmap ht
  let D := closure (convexHull ℝ (T '' C))
  have hDC : D ⊆ C :=
    closure_minimal (convexHull_min hmap.image_subset hconv) hclosed
  have hTD : T '' C ⊆ D := (subset_convexHull ℝ _).trans subset_closure
  have hD : invariantMember C T D :=
    ⟨hDC, (hC.image T).mono hTD, isClosed_closure, (convex_convexHull ℝ _).closure,
      fun x hx => hTD ⟨x, hDC hx, rfl⟩⟩
  have hcompact : IsCompact D := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨ht.convexHull.closure, isClosed_closure.isComplete⟩
  let S : Set (Set E) := {K | K ⊆ D ∧ invariantMember C T K}
  have hDS : D ∈ S := ⟨Subset.rfl, hD⟩
  have hbound (c : Set (Set E)) (hc : c ⊆ S) (hchain : IsChain (· ⊆ ·) c)
      (hcn : c.Nonempty) : ∃ M ∈ S, ∀ L ∈ c, M ⊆ L := by
    let M := ⋂₀ c
    obtain ⟨K, hKc⟩ := hcn
    have hMC : M ⊆ D := (sInter_subset_of_mem hKc).trans (hc hKc).1
    have hclosedM : IsClosed M := isClosed_sInter fun L hL => (hc hL).2.2.2.1
    have hMn : M.Nonempty := by
      let : Nonempty c := ⟨⟨K, hKc⟩⟩
      apply IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      · intro L hL J hJ
        rcases hchain.total hL hJ with h | h
        · exact ⟨L, hL, Subset.rfl, h⟩
        · exact ⟨J, hJ, h, Subset.rfl⟩
      · exact fun L hL => (hc hL).2.2.1
      · exact fun L hL => hcompact.of_isClosed_subset (hc hL).2.2.2.1 (hc hL).1
      · exact fun L hL => (hc hL).2.2.2.1
    refine ⟨M, ⟨hMC, hMC.trans hDC, hMn, hclosedM, ?_, ?_⟩,
      fun L hL => sInter_subset_of_mem hL⟩
    · exact convex_sInter fun L hL => (hc hL).2.2.2.2.1
    · intro x hx
      exact mem_sInter.mpr fun L hL => (hc hL).2.2.2.2.2 (mem_sInter.mp hx L hL)
  obtain ⟨K, hKD, hK⟩ := zorn_superset_nonempty S hbound D hDS
  refine ⟨K, hK.1.2, ?_⟩
  intro L hL hLK
  exact hK.2 ⟨hLK.trans hKD, hL⟩ hLK
