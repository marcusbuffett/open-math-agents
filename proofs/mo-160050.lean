import OMAStatements.S_mo_160050
import Mathlib

open Finset OMA.S_mo_160050

private theorem improves (key : Sheet) (i : Fin 91) (c : Fin 5) :
    score key (probe none) < score key (probe (some (i, c))) ↔
      c.succ = key (question i) := by
  let j := question i
  let f := fun k : Fin 100 => if (0 : Fin 6) = key k then (1 : ℕ) else 0
  let g := fun k : Fin 100 =>
    if Function.update (fun _ : Fin 100 => (0 : Fin 6)) j c.succ k = key k then 1 else 0
  change (∑ k, f k) < (∑ k, g k) ↔ _
  rw [← sum_erase_add univ f (mem_univ j), ← sum_erase_add univ g (mem_univ j)]
  have hs : ∑ k ∈ univ.erase j, f k = ∑ k ∈ univ.erase j, g k := by
    apply sum_congr rfl
    intro k hk
    simp [f, g, (mem_erase.mp hk).1]
  rw [hs]
  simp only [Nat.add_lt_add_iff_left, f, g, Function.update_self]
  by_cases h : c.succ = key j
  · have hzero : (0 : Fin 6) ≠ key j := fun hz => Fin.succ_ne_zero c (h.trans hz.symm)
    simp [j, h, hzero]
  · simp [j, h]

private theorem decode_agrees (key : Sheet) (i : Fin 91) :
    decode (fun p => score key (probe p)) (question i) = key (question i) := by
  have hval : (question i).val < 91 := i.isLt
  unfold decode
  rw [dif_pos hval]
  change (if h : (univ.filter fun c : Fin 5 =>
      score key (probe none) < score key (probe (some (i, c)))).Nonempty
    then ((univ.filter fun c : Fin 5 =>
      score key (probe none) < score key (probe (some (i, c)))).min' h).succ
    else 0) = _
  split
  · rename_i h
    exact (improves key i _).mp (mem_filter.mp (min'_mem _ h)).2
  · rename_i h
    generalize heq : key (question i) = k
    refine Fin.cases (fun _ => rfl) (fun c hc => ?_) k heq
    exact (h ⟨c, mem_filter.mpr ⟨mem_univ _, (improves key i c).mpr hc.symm⟩⟩).elim

theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  constructor
  · simp [Probe]
  · intro key
    let I : Finset (Fin 100) := univ.image question
    have hI : I.card = 91 := by
      rw [card_image_of_injective _]
      · simp
      · intro i j h
        exact Fin.ext (congrArg (fun k : Fin 100 => k.val) h)
    have hs : (∑ i ∈ I, if decode (fun p => score key (probe p)) i = key i
        then 1 else 0 : ℕ) = 91 := by
      rw [← hI, card_eq_sum_ones]
      apply sum_congr rfl
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      simp [decode_agrees]
    have hle : 91 ≤ score key (decode (fun p => score key (probe p))) :=
      hs ▸ sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => Nat.zero_le _)
    omega
