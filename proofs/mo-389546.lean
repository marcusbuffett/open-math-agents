import OMAStatements.S_mo_389546


open OMA.S_mo_389546

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B v u w L R hA hB hLR hvL hvR hcover hsep hdeg a b
  obtain ⟨a, ka, ha⟩ := a
  obtain ⟨b, kb, hb⟩ := b
  let base : V → Fin 3 := fun x => if x ∈ R then kb x else ka x
  have hthird : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨d, hdu, hdw⟩ := hthird (base u) (base w)
  let color : V → Fin 3 := fun x => if x = v then d else base x
  have hL : ∀ x ∈ L, color x = ka x := by
    intro x hx
    have hne : x ≠ v := fun h => hvL (h ▸ hx)
    simp [color, base, hne, Set.disjoint_left.mp hLR hx]
  have hR : ∀ x ∈ R, color x = kb x := by
    intro x hx
    have hne : x ≠ v := fun h => hvR (h ▸ hx)
    simp [color, base, hne, hx]
  have hV : ∀ x, G.Adj v x → color v ≠ color x := by
    intro x hx
    have hne : x ≠ v := hx.ne.symm
    simp only [color, if_pos rfl, if_neg hne]
    rcases hdeg x hx with rfl | rfl
    · exact hdu
    · exact hdw
  let k : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk color (by
    intro x y hxy
    rcases hcover x with hx | hx | rfl
    · rcases hcover y with hy | hy | rfl
      · rw [hL _ hx, hL _ hy]
        exact ka.valid hxy
      · exact (hsep _ hx _ hy hxy).elim
      · exact (hV _ hxy.symm).symm
    · rcases hcover y with hy | hy | rfl
      · exact (hsep _ hy _ hx hxy.symm).elim
      · rw [hR _ hx, hR _ hy]
        exact kb.valid hxy
      · exact (hV _ hxy.symm).symm
    · exact hV _ hxy)
  refine ⟨⟨fun x => k x, k, fun _ => rfl⟩, ?_, ?_⟩
  · intro x
    exact (hL x (hA x.property)).trans (ha x)
  · intro y
    exact (hR y (hB y.property)).trans (hb y)
