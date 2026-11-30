import OMAStatements.S_mo_298971

open OMA.S_mo_298971
open scoped BigOperators

private theorem closed_after_distributive_step {A : Type*} (f g : Operation A) (S : Set A)
    (hd : Distributes f g) (hc : ClosedUnder g S) : ClosedUnder g (closure f S) := by
  have combine (I : Finset (Fin g.1)) :
      ∀ y : Fin g.1 → A, (∀ j ∈ I, Generated f S (y j)) →
        (∀ j ∉ I, y j ∈ S) → Generated f S (g.2 y) := by
    induction I using Finset.induction_on with
    | empty =>
      intro y _ hs
      exact Generated.base (hc y (fun j => hs j (by simp)))
    | @insert i I hi ih =>
      intro y hy hs
      have replace (x : A) (hx : Generated f S x) :
          Generated f S (g.2 (Function.update y i x)) := by
        induction hx with
        | base hx =>
          apply ih
          · intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simpa [Function.update_of_ne hji] using hy j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa using hx
            · simpa [Function.update_of_ne hji] using hs j (by simp [hji, hj])
        | step x _ ihx =>
          rw [hd y i x]
          exact Generated.step _ ihx
      simpa using replace (y i) (hy i (Finset.mem_insert_self i I))
  intro y hy
  exact combine Finset.univ y (fun j _ => hy j) (by simp)

private theorem closed_through_list {A : Type*} (fs : List (Operation A))
    (g : Operation A) (S : Set A) (hs : ClosedUnder g S)
    (hd : ∀ f ∈ fs, Distributes f g) :
    ClosedUnder g (fs.foldl (fun T f => closure f T) S) := by
  induction fs generalizing S with
  | nil => exact hs
  | cons f fs ih =>
    exact ih (closure f S) (closed_after_distributive_step f g S (hd f (by simp)) hs)
      (fun k hk => hd k (by simp [hk]))

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  refine ⟨@closed_after_distributive_step, ?_⟩
  intro A fs S hp g hg
  induction fs generalizing S with
  | nil => simp at hg
  | cons f fs ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hg with rfl | hg
    · exact closed_through_list fs g (closure g S) (fun x hx => Generated.step x hx) hf
    · exact ih (closure f S) ht hg
