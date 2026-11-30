import OMAStatements.S_mo_469142

open OMA.S_mo_469142
open scoped BigOperators

open Finset

private def prepend {m : ℕ} (a : Fin m) : List (Fin m) ↪ List (Fin m) :=
  ⟨(a :: ·), by intro x y h; exact (List.cons.inj h).2⟩

private theorem accepted_cons {m n : ℕ} {separated : Bool} {last : Option (Fin m)}
    {c : Profile m} {a : Fin m} {w : List (Fin m)} :
    Accepted separated last c (n+1) (a :: w) ↔
      (0 < c a ∧ Allowed separated last a) ∧ Accepted separated (some a) (Lower c a) n w := by
  simp only [Accepted, List.length_cons, Nat.succ.injEq, SeparatedFrom]
  constructor
  · rintro ⟨hw, hcount, ha, ht⟩
    have hca := hcount a
    simp at hca
    refine ⟨⟨by omega, ha⟩, hw, ?_, ht⟩
    intro b
    by_cases hb : b = a
    · subst b
      simp [Lower]
      omega
    · simpa [Lower, hb, Ne.symm hb, List.count_cons] using hcount b
  · rintro ⟨⟨hca, ha⟩, hw, hcount, ht⟩
    refine ⟨hw, ?_, ha, ht⟩
    intro b
    by_cases hb : b = a
    · subst b
      have hc := hcount a
      simp [Lower] at hc
      simp
      omega
    · simpa [Lower, hb, Ne.symm hb, List.count_cons] using hcount b

theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  classical
  intro m n separated
  induction n with
  | zero =>
    intro last c
    by_cases hc : ∀ a, c a = 0
    · refine ⟨{[]}, fun w => ?_, by simp [enumerate, hc]⟩
      cases w <;> simp [Accepted, SeparatedFrom, hc]
    · refine ⟨∅, fun w => ?_, by simp [enumerate, hc]⟩
      cases w <;> simp [Accepted, SeparatedFrom, eq_comm, hc]
  | succ n ih =>
    intro last c
    choose tails htmem htcard using fun a : Fin m => ih (some a) (Lower c a)
    let options := univ.filter (fun a : Fin m => 0 < c a ∧ Allowed separated last a)
    let group (a : Fin m) := (tails a).map (prepend a)
    refine ⟨options.biUnion group, ?_, ?_⟩
    · intro w
      cases w with
      | nil =>
        simp [Accepted, group, prepend]
      | cons a w =>
        rw [mem_biUnion, accepted_cons]
        constructor
        · rintro ⟨b, hb, hw⟩
          obtain ⟨v, hv, he⟩ := mem_map.mp hw
          change b :: v = a :: w at he
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact ⟨(mem_filter.mp hb).2, (htmem _ _).mp hv⟩
        · rintro ⟨ha, hw⟩
          exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, mem_map.mpr ⟨w, (htmem _ _).mpr hw, rfl⟩⟩
    · have hd : (options : Set (Fin m)).PairwiseDisjoint group := by
        intro a _ b _ hab
        apply Finset.disjoint_left.mpr
        intro w
        simp only [group, mem_map, prepend]
        rintro ⟨v, _, rfl⟩ ⟨z, _, hz⟩
        exact hab (List.cons.inj hz).1.symm
      rw [card_biUnion hd]
      simp [group, htcard, options, enumerate]
