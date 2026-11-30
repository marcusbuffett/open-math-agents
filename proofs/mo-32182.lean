import OMAStatements.S_mo_32182
import Mathlib

open OMA.S_mo_32182

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro C A Q step R
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun r => {t | Q t.1.1 t.1.2 ∧
      (t.1.1, t.2.val.1) ∈ step r.val.1 ∧
      (t.1.2, t.2.val.2) ∈ step r.val.2}, ?_⟩
    intro r
    refine ⟨?_, ?_, fun t ht => ht.1⟩
    · ext p
      rcases p with ⟨a, x'⟩
      constructor
      · rintro ⟨t, ht, heq⟩
        rw [← heq]
        exact ht.2.1
      · intro hx
        obtain ⟨b, y', hQ, hy, hR⟩ := hb _ _ r.property a x' hx
        exact ⟨((a, b), ⟨(x', y'), hR⟩), ⟨hQ, hx, hy⟩, rfl⟩
    · rintro _ ⟨t, ht, heq⟩
      rw [← heq]
      exact ht.2.2
  · rintro ⟨hs, witness, hw⟩
    refine ⟨hs, ?_⟩
    intro x y hxy a x' hx
    let r : R := ⟨(x, y), hxy⟩
    have h := hw r
    rw [← h.1] at hx
    obtain ⟨⟨⟨a', b⟩, ⟨⟨x'', y'⟩, hR⟩⟩, ht, heq⟩ := hx
    change (a', x'') = (a, x') at heq
    cases heq
    exact ⟨b, y', h.2.2 _ ht, h.2.1 ⟨_, ht, rfl⟩, hR⟩
