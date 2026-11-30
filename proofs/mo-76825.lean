import OMAStatements.S_mo_76825

open SimpleGraph OMA.S_mo_76825

private theorem distance_add {V : Type} (G : SimpleGraph V) (hG : G.Connected)
    (u v : V) (huv : u ≠ v) (x y : V) :
    (addShortcut G (u, v)).dist x y = shortcutDistance G.dist (u, v) x y := by
  let H := G ⊔ edge u v
  have hle : G ≤ H := le_sup_left
  have hH : H.Connected := hG.mono hle
  have hnew : H.Adj u v :=
    (show edge u v ≤ H from le_sup_right) ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  have old (a b : V) : H.dist a b ≤ G.dist a b := (hG a b).dist_anti hle
  have steer (a b r s : V) (he : H.Adj r s) :
      H.dist a b ≤ G.dist a r + 1 + G.dist s b := by
    have h₁ := hH.dist_triangle (u := a) (v := r) (w := b)
    have h₂ := hH.dist_triangle (u := r) (v := s) (w := b)
    have h₃ := dist_eq_one_iff_adj.mpr he
    have := old a r
    have := old s b
    omega
  have lower {a b : V} (p : H.Walk a b) (hp : p.edges.Nodup) :
      shortcutDistance G.dist (u, v) a b ≤ p.length := by
    induction p with
    | nil => simp [shortcutDistance]
    | @cons a c b hc p ih =>
      rw [Walk.edges_cons, List.nodup_cons] at hp
      rw [Walk.length_cons]
      by_cases hg : G.Adj a c
      · have htail := ih hp.2
        have ht (d : V) : G.dist a d ≤ 1 + G.dist c d := by
          simpa [dist_eq_one_iff_adj.mpr hg] using hG.dist_triangle (u := a) (v := c) (w := d)
        have h₁ := ht b
        have h₂ := ht u
        have h₃ := ht v
        simp only [shortcutDistance, Prod.fst, Prod.snd] at htail ⊢
        omega
      · have hn : (edge u v).Adj a c := (show G.Adj a c ∨ (edge u v).Adj a c from hc).resolve_left hg
        have hcset : s(a, c) = s(u, v) := (((adj_edge (s := u) (t := v)).mp hn).1).symm
        have htrans (e : Sym2 V) (he : e ∈ p.edges) : e ∈ G.edgeSet := by
          have hmem := p.edges_subset_edgeSet he
          change e ∈ (G ⊔ edge u v).edgeSet at hmem
          rw [edgeSet_sup, edgeSet_edge_of_ne huv] at hmem
          rcases hmem with h | h
          · exact h
          · exact (hp.1 (by simpa [Set.mem_singleton_iff.mp h, hcset] using he)).elim
        have hd : G.dist c b ≤ p.length := by
          simpa only [Walk.length_transfer] using (G.dist_le (p.transfer G htrans))
        rcases (edge_adj u v a c).mp hn |>.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [shortcutDistance, SimpleGraph.dist_self, zero_add]
          omega
        · simp only [shortcutDistance, SimpleGraph.dist_self, zero_add]
          omega
  change H.dist x y = _
  apply le_antisymm
  · exact le_min (old x y) (le_min (steer x y u v hnew) (steer x y v u hnew.symm))
  · obtain ⟨p, hp, hl⟩ := hH.exists_path_of_dist x y
    exact hl ▸ lower p hp.edges_nodup


theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts hs
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv tail ih =>
    simp only [List.foldl_cons]
    have hnew : (addShortcut G uv).Connected := hG.mono le_sup_left
    have hd : (addShortcut G uv).dist = shortcutDistance G.dist uv :=
      funext fun x => funext fun y =>
        distance_add G hG uv.1 uv.2 (hs uv (by simp)) x y
    rw [← hd]
    exact ih _ hnew (fun ab hab => hs ab (List.mem_cons_of_mem _ hab))
