import OMAStatements.S_mo_56683

open OMA.S_mo_56683

theorem OMA.solution : type_of% @OMA.S_mo_56683.main := by
  constructor
  · intro s
    have hs : 0 ≤ s.val.1 ∧ (s.val.1 = 0 → s.val.2 = 0) := s.property
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl (Subtype.ext (Prod.ext h.symm (hs.2 h.symm)))
    · right
      have hw : s.val.1 ≠ 0 := ne_of_gt h
      refine ⟨⟨⟨s.val.1, h⟩, mean s⟩, ?_, ?_⟩
      · apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rfl
        · change s.val.1 * (s.val.2 / s.val.1) = s.val.2
          field_simp
      · intro x hx
        have hwx : x.1.val = s.val.1 := congrArg (fun a : Summaries => a.val.1) hx
        have hmx : x.1.val * x.2 = s.val.2 := congrArg (fun a : Summaries => a.val.2) hx
        apply Prod.ext (Subtype.ext hwx)
        change x.2 = s.val.2 / s.val.1
        apply (eq_div_iff hw).mpr
        rw [← hwx, mul_comm]
        exact hmx
  constructor
  · intros
    rfl
  · refine ⟨Multiset.sumAddMonoidHom, ⟨by simp, ?_⟩, ?_⟩
    · intro groups
      change (groups.map Multiset.sum).sum = groups.join.sum
      induction groups using Multiset.induction_on with
      | empty => simp
      | cons group groups ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.join_cons, Multiset.sum_add, ih]
    · intro f hf
      apply AddMonoidHom.ext
      intro groups
      induction groups using Multiset.induction_on with
      | empty => simp
      | cons item groups ih =>
        rw [← Multiset.singleton_add, map_add, map_add, hf.1, ih]
        simp
