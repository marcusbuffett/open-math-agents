import OMAStatements.S_mo_176061
import Mathlib

open Finset Relation OMA.S_mo_176061

private theorem swap_positions {n : ℕ} {i j : Fin n} (hij : j.val = i.val + 1)
    (a b : Fin n) :
    Equiv.swap i j b < Equiv.swap i j a ↔
      (a = i ∧ b = j) ∨ (b < a ∧ ¬ (a = j ∧ b = i)) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all <;> omega

private theorem add_inversion {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : j.val = i.val + 1) (h : p i < p j) :
    inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
  ext ⟨a, b⟩
  simp only [inversions, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    Equiv.symm_trans_apply, Equiv.symm_swap, swap_positions hij]
  have hi : p.symm a = i ↔ a = p i := p.symm_apply_eq
  have hj : p.symm b = j ↔ b = p j := p.symm_apply_eq
  have hj' : p.symm a = j ↔ a = p j := p.symm_apply_eq
  have hi' : p.symm b = i ↔ b = p i := p.symm_apply_eq
  rw [hi, hj, hj', hi']
  constructor
  · rintro ⟨hab, heq | ⟨hle, _⟩⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hab, hle⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hab, hle⟩)
    · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hab, Or.inr ⟨hle, by rintro ⟨rfl, rfl⟩; exact (not_lt_of_ge h.le) hab⟩⟩

private theorem new_pair {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : j.val = i.val + 1) : (p i, p j) ∉ inversions p := by
  simp [inversions]
  omega

private theorem step_subset {n : ℕ} {p q : Equiv.Perm (Fin n)} (h : descends p q) :
    inversions p ⊂ inversions q := by
  obtain ⟨i, j, hij, h, rfl⟩ := h
  rw [add_inversion p hij h]
  exact ssubset_insert (new_pair p hij)

private theorem adjacent_descent {n : ℕ} (p q : Equiv.Perm (Fin n)) (hne : p ≠ q) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ q.symm (p j) < q.symm (p i) := by
  have hnot : ¬ StrictMono (fun i => q.symm (p i)) := by
    intro h
    apply hne
    apply Equiv.ext
    intro i
    exact q.symm_apply_eq.mp (congrFun h.eq_id i)
  cases n with
  | zero =>
    exact (hne (Subsingleton.elim _ _)).elim
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i.castSucc, i.succ, rfl, hi.lt_of_ne ?_⟩
    intro he
    have heq := congrArg (fun k : Fin (n + 1) => k.val)
      (p.injective (q.symm.injective he))
    simp only [Fin.val_castSucc, Fin.val_succ] at heq
    omega

private theorem path_of_subset {n : ℕ} (p q : Equiv.Perm (Fin n))
    (h : inversions p ⊆ inversions q) : ReflTransGen descends p q := by
  generalize hd : (inversions q).card - (inversions p).card = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases he : p = q
    · subst q
      exact .refl
    obtain ⟨i, j, hij, hq⟩ := adjacent_descent p q he
    have hij' : i < j := by omega
    have hp : p i < p j := by
      by_contra! hle
      have hlt := hle.lt_of_ne (fun he => hij'.ne (p.injective he.symm))
      have hmem : (p j, p i) ∈ inversions p := by simp [inversions, hlt, hij']
      have hmem' := h hmem
      exact (not_lt_of_ge hq.le) (by simpa [inversions, hlt] using hmem')
    let r := (Equiv.swap i j).trans p
    have hr : descends p r := ⟨i, j, hij, hp, rfl⟩
    have hri : inversions r = insert (p i, p j) (inversions p) := add_inversion p hij hp
    have hrq : inversions r ⊆ inversions q := by
      rw [hri]
      refine insert_subset ?_ h
      simp [inversions, hp, hq]
    have hrc : (inversions r).card = (inversions p).card + 1 := by
      rw [hri, card_insert_of_notMem (new_pair p hij)]
    have hle := card_le_card hrq
    have hlt : (inversions q).card - (inversions r).card < d := by omega
    exact (ih _ hlt r hrq rfl).head hr

theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  have eqv (p q : Equiv.Perm (Fin n)) :
      TransGen descends p q ↔ inversions p ⊂ inversions q := by
    constructor
    · intro h
      induction h with
      | single h => exact step_subset h
      | tail _ h ih => exact ih.trans (step_subset h)
    · intro h
      have hpath := path_of_subset p q h.subset
      cases hpath with
      | refl => exact (h.ne rfl).elim
      | tail h₁ h₂ => exact TransGen.trans_right h₁ (TransGen.single h₂)
  refine ⟨eqv, ?_⟩
  classical
  have eqvSub :
      {pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // TransGen descends pq.1 pq.2} ≃
      ↑((univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        fun pq => inversions pq.1 ⊂ inversions pq.2) :=
    Equiv.subtypeEquivRight (fun pq => (eqv pq.1 pq.2).trans (by simp))
  exact (Nat.card_congr eqvSub).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
