import OMAStatements.S_mo_361180

open OMA.S_mo_361180

private theorem readPointer_injective (m : ℕ) :
    Function.Injective (fun a : Bool ⊕ Fin m => fun x => readPointer x a) := by
  intro a b h
  cases a with
  | inl c =>
    cases b with
    | inl d =>
      exact congrArg Sum.inl (congrFun h (fun _ => false))
    | inr i =>
      have h' := congrFun h (fun _ => !c)
      cases c <;> cases h'
  | inr i =>
    cases b with
    | inl c =>
      have h' := congrFun h (fun _ => !c)
      cases c <;> cases h'
    | inr j =>
      by_cases hij : i = j
      · rw [hij]
      · have h' := congrFun h (fun t => decide (t = i))
        simp [readPointer, Ne.symm hij] at h'

theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m n f
    constructor
    · rintro ⟨hcoords, horder⟩
      have hex (j : Fin n) : ∃ a : Bool ⊕ Fin m, ∀ x, readPointer x a = f x j := by
        rcases hcoords j with ⟨b, hb⟩ | ⟨i, hi⟩
        · exact ⟨.inl b, fun x => (hb x).symm⟩
        · exact ⟨.inr i, fun x => (hi x).symm⟩
      choose a ha using hex
      let p : Bool ⊕ Fin n → Bool ⊕ Fin m := Sum.elim Sum.inl a
      have he : evaluate p = f := by
        funext x j
        exact ha j x
      have hp : orderedPointer p := by
        refine ⟨fun _ => rfl, ?_⟩
        intro j k i l hjk hj hk
        apply horder j k i l hjk
        · intro x
          have hh := ha j x
          change a j = .inr i at hj
          rw [hj] at hh
          exact hh.symm
        · intro x
          have hh := ha k x
          change a k = .inr l at hk
          rw [hk] at hh
          exact hh.symm
      refine ⟨p, ⟨hp, he⟩, ?_⟩
      intro q hq
      funext v
      cases v with
      | inl b => rw [hq.1.1, hp.1]
      | inr j =>
        apply readPointer_injective m
        funext x
        exact congrFun (congrFun (hq.2.trans he.symm) x) j
    · rintro ⟨p, ⟨hp, rfl⟩, _⟩
      constructor
      · intro j
        cases h : p (.inr j) with
        | inl b => exact Or.inl ⟨b, fun x => by simp [evaluate, h, readPointer]⟩
        | inr i => exact Or.inr ⟨i, fun x => by simp [evaluate, h, readPointer]⟩
      · intro j k i l hjk hj hk
        apply hp.2 j k i l hjk
        · exact readPointer_injective m (funext hj)
        · exact readPointer_injective m (funext hk)
  · intro m n k p q hp hq
    constructor
    · refine ⟨fun b => by simp [Function.comp_apply, hp.1, hq.1], ?_⟩
      intro j k' i l hjk hj hk
      change p (q (.inr j)) = .inr i at hj
      change p (q (.inr k')) = .inr l at hk
      cases hj' : q (.inr j) with
      | inl c => rw [hj', hp.1] at hj; contradiction
      | inr x =>
        cases hk' : q (.inr k') with
        | inl c => rw [hk', hp.1] at hk; contradiction
        | inr y =>
          rw [hj'] at hj
          rw [hk'] at hk
          exact hp.2 x y i l (hq.2 j k' x y hjk hj' hk') hj hk
    · funext x j
      cases h : q (.inr j) <;> simp [evaluate, readPointer, Function.comp_apply, h, hp.1]
  · intro n
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    intro j k i l hjk hj hk
    cases hj
    cases hk
    exact hjk
