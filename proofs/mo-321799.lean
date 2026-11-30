import OMAStatements.S_mo_321799

open OMA.S_mo_321799
open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_321799.main := by
  constructor
  · intro X _ _ f h x
    by_contra hx
    let g := Function.update f x x
    have hfx : f x ≠ x := fun e => hx (congrArg f e)
    have hgood (y : X) (hy : f (f y) = f y) : g (g y) = g y := by
      by_cases e : y = x
      · subst y
        simp [g]
      · have hne : f y ≠ x := by
          intro he
          rw [he] at hy
          exact hfx hy
        simp [g, Function.update_of_ne e, Function.update_of_ne hne, hy]
    have hsub :
        (Finset.univ.filter fun y => g (g y) ≠ g y) ⊆
        (Finset.univ.filter fun y => f (f y) ≠ f y) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact fun e => hy (hgood y e)
    have hstrict : (Finset.univ.filter fun y => g (g y) ≠ g y) ⊂
        (Finset.univ.filter fun y => f (f y) ≠ f y) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro he
      have hh : x ∈ Finset.univ.filter (fun y => g (g y) ≠ g y) := by simpa [he] using hx
      simpa [g] using hh
    exact (not_lt_of_ge (h x x)) (Finset.card_lt_card hstrict)
  · refine ⟨fun _ a b => a && b, ?_, ?_⟩
    · decide
    · decide
