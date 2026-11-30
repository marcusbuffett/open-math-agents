import OMAStatements.S_mo_435179

open OMA.S_mo_435179
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro hw a
    let d := aᶜ ⊔ (aᶜ)ᶜ
    have hmax : (d ⇨ w) = w := by
      apply hw _ le_himp
      refine ⟨[aᶜ], ?_, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu
        subst u
        exact compl_compl_compl a
      · simpa only [List.foldr_cons, List.foldr_nil, inf_top_eq, d] using himp_inf_self d w
    rw [← sup_himp_distrib]
    exact hmax.le
  · intro h v hw hv
    obtain ⟨us, hreg, hEq⟩ := hv
    have hsingle (u : L) (hu : (uᶜ)ᶜ = u) : (u ⊔ uᶜ ⇨ w) = w := by
      apply le_antisymm _ le_himp
      simpa only [sup_himp_distrib, hu, inf_comm] using h u
    have hfold : ∀ xs : List L, (∀ u ∈ xs, (uᶜ)ᶜ = u) →
        (xs.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ⇨ w) = w := by
      intro xs
      induction xs with
      | nil => simp
      | cons u xs ih =>
        intro hs
        rw [List.foldr_cons, ← himp_himp, ih (fun a ha => hs a (List.mem_cons_of_mem u ha))]
        exact hsingle u (hs u List.mem_cons_self)
    apply le_antisymm _ hw
    rw [← hfold us hreg]
    exact le_himp_iff.2 (hEq.trans_le inf_le_left)
