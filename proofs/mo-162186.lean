import OMAStatements.S_mo_162186
import Mathlib

open Finset OMA.S_mo_162186

private def remaining {m n : ℕ} (f : CNF m n) (s : State m n) : List (Bool → Bool) :=
  (List.ofFn (f s.1)).drop s.2.val

private theorem recognizes {m n : ℕ} (f : CNF m n) (s : State m n) (w : List Bool) :
    w ∈ (rejectedMachine f).acceptsFrom {s} ↔
      List.Forall₂ (fun test bit => test bit = false) (remaining f s) w := by
  induction w generalizing s with
  | nil =>
    simp only [NFA.mem_acceptsFrom, NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_right,
      List.forall₂_nil_right_iff, remaining, List.drop_eq_nil_iff, List.length_ofFn]
    change s.2.val = n ↔ n ≤ s.2.val
    have h := s.2.isLt
    omega
  | cons bit w ih =>
    rw [NFA.mem_acceptsFrom, NFA.evalFrom_cons, NFA.stepSet_singleton]
    change (w ∈ (rejectedMachine f).acceptsFrom ((rejectedMachine f).step s bit)) ↔ _
    have hempty : (rejectedMachine f).evalFrom ∅ w = ∅ := by
      apply Set.ext
      intro t
      rw [NFA.mem_evalFrom_iff_exists]
      simp
    by_cases hs : s.2.val < n
    · let next : State m n := (s.1, ⟨s.2.val + 1, by omega⟩)
      have hrem : remaining f s = f s.1 ⟨s.2.val, hs⟩ :: remaining f next := by
        simp only [remaining, next]
        rw [← List.cons_getElem_drop_succ (h := by simpa using hs)]
        simp
      rw [hrem, List.forall₂_cons]
      by_cases hb : f s.1 ⟨s.2.val, hs⟩ bit = false
      · have hstep : (rejectedMachine f).step s bit = {next} := by
          ext t
          simp only [rejectedMachine, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨ht, ht', _⟩
            exact Prod.ext ht (Fin.ext ht')
          · rintro rfl
            exact ⟨rfl, rfl, hs, hb⟩
        rw [hstep, ih, and_iff_right hb]
      · have hstep : (rejectedMachine f).step s bit = ∅ := by
          ext t
          simp [rejectedMachine, hb]
        simp [hstep, hb, NFA.mem_acceptsFrom, hempty]
    · have hrem : remaining f s = [] := by
        simp [remaining, List.drop_eq_nil_iff, Nat.le_of_not_lt hs]
      have hstep : (rejectedMachine f).step s bit = ∅ := by
        ext t
        simp [rejectedMachine, hs]
      simp [hrem, hstep, NFA.mem_acceptsFrom, hempty]

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  classical
  intro m n f
  have hacc (a : Fin n → Bool) : List.ofFn a ∈ (rejectedMachine f).accepts ↔
      ∃ j, rejectsClause f j a := by
    rw [NFA.mem_accepts]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨s, hs, he⟩ := NFA.mem_evalFrom_iff_exists.mp he
      have hf := (recognizes f s (List.ofFn a)).mp ⟨t, ht, he⟩
      have hs' : s.2.val = 0 := hs
      refine ⟨s.1, fun i => ?_⟩
      simp only [remaining, hs', List.drop_zero] at hf
      simpa [List.get_ofFn] using
        hf.get (i := i.val) (by simpa using i.isLt) (by simpa using i.isLt)
    · rintro ⟨j, hj⟩
      let s : State m n := (j, 0)
      have hf : List.Forall₂ (fun test bit => test bit = false)
          (remaining f s) (List.ofFn a) := by
        simp only [remaining, s, Fin.val_zero, List.drop_zero, List.forall₂_iff_get,
          List.length_ofFn, List.get_ofFn, true_and]
        intro i h₁ h₂
        exact hj ⟨i, h₁⟩
      obtain ⟨t, ht, he⟩ := (recognizes f s (List.ofFn a)).mpr hf
      exact ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨s, rfl, he⟩⟩
  have hnot (a : Fin n → Bool) :
      (List.ofFn a ∈ (rejectedMachine f).accepts) ↔ ¬ satisfies f a := by
    rw [hacc]
    simp [rejectsClause, satisfies]
  refine ⟨hacc, ?_, ?_⟩
  · let P := fun a : Fin n → Bool => List.ofFn a ∈ (rejectedMachine f).accepts
    have hc : Nat.card {a // ¬ P a} = Nat.card {a // satisfies f a} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun a => by
        change ¬ (List.ofFn a ∈ (rejectedMachine f).accepts) ↔ _
        rw [hnot, not_not])
    rw [← hc]
    have hsum := Nat.card_congr (Equiv.sumCompl P)
    simpa [Nat.card_sum, Nat.card_eq_fintype_card] using hsum
  · simp [hnot]
