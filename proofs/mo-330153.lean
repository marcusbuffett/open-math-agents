import OMAStatements.S_mo_330153

open OMA.S_mo_330153

theorem OMA.solution : type_of% @OMA.S_mo_330153.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A X a inst
    let forward (h : Hom a.ops (events X)) : {f : X → Points a.ops // Measurable f} :=
      ⟨transpose h, fun _ ⟨b, hb⟩ => hb ▸ (h.val b).property⟩
    let backward (f : {f : X → Points a.ops // Measurable f}) :
        Hom a.ops (events X) :=
      ⟨fun b => ⟨f.val ⁻¹' evalSet b, f.property (ev a.ops b).property⟩, by
        refine ⟨?_, ?_, ?_⟩
        · apply Subtype.ext
          ext x
          exact iff_of_eq (f.val x).property.1
        · intro b
          apply Subtype.ext
          ext x
          exact iff_of_eq ((f.val x).property.2.1 b)
        · intro b
          apply Subtype.ext
          ext x
          change (f.val x).val (a.ops.join b) ↔ x ∈ ⋃ n, f.val ⁻¹' evalSet (b n)
          rw [Set.mem_iUnion]
          exact iff_of_eq ((f.val x).property.2.2 b)⟩
    exact ⟨⟨forward, backward, fun h => Subtype.ext rfl,
      fun f => Subtype.ext (funext fun _ => Subtype.ext rfl)⟩, fun _ _ => rfl⟩
  · intro A a
    have ev_preserves : Preserves a.ops (events (Points a.ops)) (ev a.ops) := by
      refine ⟨?_, ?_, ?_⟩
      · apply Subtype.ext
        ext p
        exact iff_of_eq p.property.1
      · intro b
        apply Subtype.ext
        ext p
        exact iff_of_eq (p.property.2.1 b)
      · intro b
        apply Subtype.ext
        ext p
        change p.val (a.ops.join b) ↔ p ∈ ⋃ n, evalSet (b n)
        rw [Set.mem_iUnion]
        exact iff_of_eq (p.property.2.2 b)
    constructor
    · intro p q h
      apply Subtype.ext
      funext b
      exact congrArg (fun t : Points (events (Points a.ops)) => t.val (ev a.ops b)) h
    · intro p
      let q : Points a.ops := ⟨p.val ∘ ev a.ops, by
        refine ⟨?_, ?_, ?_⟩
        · change p.val (ev a.ops a.ops.zero) = False
          rw [ev_preserves.1]
          exact p.property.1
        · intro b
          change p.val (ev a.ops (a.ops.neg b)) = ¬p.val (ev a.ops b)
          rw [ev_preserves.2.1]
          exact p.property.2.1 _
        · intro b
          change p.val (ev a.ops (a.ops.join b)) = (∃ n, p.val (ev a.ops (b n)))
          rw [ev_preserves.2.2]
          exact p.property.2.2 _⟩
      refine ⟨q, Subtype.ext (funext fun s => ?_)⟩
      obtain ⟨b, hb⟩ := s.property
      have : ev a.ops b = s := Subtype.ext hb
      rw [← this]
      rfl
  · intro X inst
    constructor
    · rintro ⟨e, he⟩ p
      obtain ⟨x, hx⟩ := e.surjective p
      exact ⟨x, (he x).symm.trans hx, fun y hy =>
        e.injective ((he y).trans (hy.trans hx.symm))⟩
    · intro h
      have bij : Function.Bijective (@principal X inst) := by
        constructor
        · intro x y hxy
          obtain ⟨z, _, hz⟩ := h (principal y)
          exact (hz x hxy).trans (hz y rfl).symm
        · intro p
          obtain ⟨x, hx, _⟩ := h p
          exact ⟨x, hx⟩
      let e := Equiv.ofBijective principal bij
      have he (x : X) : e x = principal x := rfl
      refine ⟨⟨e, ?_, ?_⟩, he⟩
      · rintro _ ⟨b, rfl⟩
        exact b.property
      · intro s hs
        refine ⟨⟨s, hs⟩, ?_⟩
        ext p
        obtain ⟨x, rfl⟩ := e.surjective p
        rw [Set.mem_preimage, Equiv.symm_apply_apply]
        exact Iff.rfl
