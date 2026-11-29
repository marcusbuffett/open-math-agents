import OMAStatements.S_arxiv_1810_05317

open Finset
open scoped BigOperators

private theorem triple_edges {V : Type} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
  ext e
  constructor
  · intro he
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
    have hx : x = a ∨ x = b ∨ x = c := by simpa using hsub (show x ∈ ({x, y} : Finset V) by simp)
    have hy : y = a ∨ y = b ∨ y = c := by simpa using hsub (show y ∈ ({x, y} : Finset V) by simp)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [Finset.pair_comm]
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    all_goals apply mem_powersetCard.mpr; constructor <;> simp [hab, hac, hbc]

private theorem local_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (hT : T.card = 3) :
    (if G.IsIndepSet (T : Set V) then 1 else 0) +
      ((T.powersetCard 2).filter (fun (e : Finset V) => G.IsClique (e : Set V))).card +
      (if G.IsClique (T : Set V) then 1 else 0) =
      1 + (T.filter (fun v => T.erase v ⊆ G.neighborFinset v)).card := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have hclique : G.IsClique (({a, b, c} : Finset V) : Set V) ↔
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
    rw [← SimpleGraph.is3Clique_triple_iff, SimpleGraph.isNClique_iff]
    simp [hT]
  have hcompl : Gᶜ.IsClique (({a, b, c} : Finset V) : Set V) ↔
      Gᶜ.Adj a b ∧ Gᶜ.Adj a c ∧ Gᶜ.Adj b c := by
    rw [← SimpleGraph.is3Clique_triple_iff, SimpleGraph.isNClique_iff]
    simp [hT]
  have hindep : G.IsIndepSet (({a, b, c} : Finset V) : Set V) ↔
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
    rw [← SimpleGraph.isClique_compl, hcompl]
    simp [SimpleGraph.compl_adj, hab, hac, hbc]
  have ha : ({b, c} : Finset V) ⊆ G.neighborFinset a ↔
      G.Adj a b ∧ G.Adj a c := by
    simp [insert_subset_iff, G.mem_neighborFinset]
  have hb : ({a, b, c} : Finset V).erase b ⊆ G.neighborFinset b ↔
      G.Adj a b ∧ G.Adj b c := by
    rw [erase_insert_of_ne hab, erase_insert (by simp [hbc])]
    simp [insert_subset_iff, G.mem_neighborFinset, G.adj_comm b a]
  have hc : ({a, b, c} : Finset V).erase c ⊆ G.neighborFinset c ↔
      G.Adj a c ∧ G.Adj b c := by
    rw [erase_insert_of_ne hac, erase_insert_of_ne hbc]
    simp [insert_subset_iff, G.mem_neighborFinset, G.adj_comm c a, G.adj_comm c b]
  have e₁ : ({a, b} : Finset V) ≠ {a, c} := by
    intro he
    have : b ∈ ({a, c} : Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self b)
    simp [hab.symm, hbc] at this
  have e₂ : ({a, b} : Finset V) ≠ {b, c} := by
    intro he
    have : a ∈ ({b, c} : Finset V) := he ▸ mem_insert_self _ _
    simp [hab, hac] at this
  have e₃ : ({a, c} : Finset V) ≠ {b, c} := by
    intro he
    have : a ∈ ({b, c} : Finset V) := he ▸ mem_insert_self _ _
    simp [hab, hac] at this
  rw [triple_edges hab hac hbc]
  simp only [hclique, hindep]
  by_cases ab : G.Adj a b <;> by_cases ac : G.Adj a c <;> by_cases bc : G.Adj b c <;>
    simp [ha, hb, hc, ab, ac, bc, hab, hac, hbc, e₁, e₂, e₃,
      filter_insert, filter_singleton, card_insert_of_notMem]

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05317.main := by
  classical
  intro V _ _ G _
  let n := Fintype.card V
  let vertices : Finset V := univ
  let edges := (vertices.powersetCard 2).filter (fun (e : Finset V) => G.IsClique (e : Set V))
  let triples := vertices.powersetCard 3
  let localEdges (T : Finset V) := (T.powersetCard 2).filter (fun (e : Finset V) => G.IsClique (e : Set V))
  let centered (v : V) (T : Finset V) := v ∈ T ∧ T.erase v ⊆ G.neighborFinset v
  have edgeFilter (T : Finset V) : edges.filter (· ⊆ T) = localEdges T := by
    ext e
    simp only [edges, localEdges, mem_filter, mem_powersetCard, subset_univ, true_and, vertices]
    tauto
  have edgeExtensions (e : Finset V) (he : e ∈ edges) :
      (triples.filter (e ⊆ ·)).card = n - 2 := by
    have he2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
    have hc : (vertices \ e).card = n - 2 := by rw [card_sdiff, inter_univ, he2]; simp [vertices, n]
    rw [← hc]
    symm
    refine card_nbij (fun v => insert v e) ?_ ?_ ?_
    · intro v hv
      have hve := (mem_sdiff.mp hv).2
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_insert_of_notMem hve, he2]⟩, subset_insert _ _⟩
    · intro a ha b hb h
      have hs := congrArg (· \ e) h
      rwa [insert_sdiff_cancel (mem_sdiff.mp ha).2,
        insert_sdiff_cancel (mem_sdiff.mp hb).2, singleton_inj] at hs
    · intro T hT
      obtain ⟨htr, hes⟩ := mem_filter.mp hT
      have hT3 := (mem_powersetCard.mp htr).2
      have hsub : (T \ e).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr hes, he2, hT3]
      obtain ⟨v, hv⟩ := card_eq_one.mp hsub
      have hv' : v ∈ T \ e := by rw [hv]; simp
      refine ⟨v, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv').2⟩, ?_⟩
      change insert v e = T
      rw [← singleton_union, ← hv, sdiff_union_of_subset hes]
  have edgeSum : ∑ T ∈ triples, (localEdges T).card = edges.card * (n - 2) := by
    calc
      ∑ T ∈ triples, (localEdges T).card =
          ∑ T ∈ triples, ∑ e ∈ edges, if e ⊆ T then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id, edgeFilter]
      _ = ∑ e ∈ edges, (triples.filter (e ⊆ ·)).card := by
        rw [sum_comm]
        simp only [sum_boole, Nat.cast_id]
      _ = _ := sum_const_nat edgeExtensions
  have centeredFilter (T : Finset V) :
      vertices.filter (fun v => centered v T) =
        T.filter (fun v => T.erase v ⊆ G.neighborFinset v) := by
    ext v
    simp [centered, vertices]
  have centeredExtensions (v : V) :
      (triples.filter (centered v)).card = (G.degree v).choose 2 := by
    let pairs := (G.neighborFinset v).powersetCard 2
    have hp (s : Finset V) (hs : s ∈ pairs) : v ∉ s :=
      fun h => G.irrefl (G.mem_neighborFinset v v |>.mp ((mem_powersetCard.mp hs).1 h))
    have heq : triples.filter (centered v) = pairs.image (insert v) := by
      ext T
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hT, hv, hs⟩
        refine ⟨T.erase v, mem_powersetCard.mpr ⟨hs, ?_⟩, insert_erase hv⟩
        rw [card_erase_of_mem hv, (mem_powersetCard.mp hT).2]
      · rintro ⟨s, hs, rfl⟩
        have hvs := hp s hs
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _, ?_⟩
        · rw [card_insert_of_notMem hvs, (mem_powersetCard.mp hs).2]
        · rw [erase_insert hvs]
          exact (mem_powersetCard.mp hs).1
    rw [heq, card_image_of_injOn, card_powersetCard, G.card_neighborFinset_eq_degree]
    intro a ha b hb h
    have he := congrArg (fun s : Finset V => s.erase v) h
    simpa only [erase_insert (hp a ha), erase_insert (hp b hb)] using he
  have wedgeSum :
      ∑ T ∈ triples, (T.filter (fun v => T.erase v ⊆ G.neighborFinset v)).card =
        ∑ v : V, (G.degree v).choose 2 := by
    calc
      (∑ T ∈ triples, (T.filter (fun v => T.erase v ⊆ G.neighborFinset v)).card) =
          ∑ T ∈ triples, ∑ v ∈ vertices, if centered v T then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro T _
        rw [← centeredFilter T]
        exact (sum_boole (fun v => centered v T) vertices).symm
      _ = ∑ v ∈ vertices, (triples.filter (centered v)).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        exact sum_boole (centered v) triples
      _ = _ := sum_congr rfl fun v _ => centeredExtensions v
  have h := sum_congr (s₁ := triples) rfl fun T hT => local_count G T (mem_powersetCard.mp hT).2
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, nsmul_eq_mul, mul_one] at h
  change (triples.filter (fun (s : Finset V) => G.IsIndepSet (s : Set V))).card +
    edges.card * (n - 2) + (triples.filter (fun (s : Finset V) => G.IsClique (s : Set V))).card = _
  rw [← edgeSum, ← wedgeSum, ← show triples.card = n.choose 3 by simp [triples, vertices, n]]
  exact h
