import OMAStatements.S_mo_434417
import Mathlib

open OMA.S_mo_434417

theorem OMA.solution : type_of% @OMA.S_mo_434417.main := by
  classical
  intro n G
  constructor
  · rintro ⟨l, r, hlr, hadj⟩
    let e := Tuple.sort l
    have hm : Monotone (l ∘ e) := Tuple.monotone_sort l
    let s (i : Fin n) := Finset.univ.filter (fun j : Fin n => l (e j) ≤ r (e i))
    have hi (i : Fin n) : i ∈ s i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlr _⟩
    let cutoff (i : Fin n) := (s i).sup' ⟨i, hi i⟩ id
    refine ⟨e, cutoff, fun i => Finset.le_sup' id (hi i), ?_⟩
    intro i j hij
    rw [hadj _ _ (e.injective.ne hij.ne)]
    have hleft := (hm hij.le).trans (hlr (e j))
    refine ⟨fun h => Finset.le_sup' id
      (show j ∈ s i from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩), ?_⟩
    intro h
    obtain ⟨k, hk, hkc⟩ := Finset.exists_mem_eq_sup' (s := s i) ⟨i, hi i⟩ id
    change cutoff i = k at hkc
    exact ⟨hleft, (hm (hkc ▸ h)).trans (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨e, r, hr, hadj⟩
    let l' (i : Fin n) : ℝ := (e.symm i).val
    let r' (i : Fin n) : ℝ := (r (e.symm i)).val
    refine ⟨l', r', fun i => by
      change ((e.symm i).val : ℝ) ≤ ((r (e.symm i)).val : ℝ)
      exact_mod_cast hr (e.symm i), ?_⟩
    have forward (i j : Fin n) (h : i < j) :
        G.Adj (e i) (e j) ↔ l' (e i) ≤ r' (e j) ∧ l' (e j) ≤ r' (e i) := by
      have hij : i ≤ r j := h.le.trans (hr j)
      simp only [l', r', Equiv.symm_apply_apply, Nat.cast_le]
      exact (hadj i j h).trans (and_iff_right hij).symm
    intro a b hab
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rcases lt_or_gt_of_ne (e.injective.ne_iff.mp hab) with h | h
    · exact forward i j h
    · rw [G.adj_comm, and_comm]
      exact forward j i h
