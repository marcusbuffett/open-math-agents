import OMAStatements.S_mo_437069
import Mathlib

open SimpleGraph OMA.S_mo_437069
open scoped BigOperators

private theorem predecessor {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (v w : V) (n : ℕ) (hw : G.dist v w = n + 1) :
    ∃ u, G.Adj w u ∧ G.dist v u = n := by
  obtain ⟨path, hp⟩ := hG.exists_walk_length_eq_dist w v
  rw [dist_comm, hw] at hp
  cases path with
  | nil => simp at hp
  | cons hwu tail =>
    refine ⟨_, hwu, ?_⟩
    have ht := G.dist_le tail
    rw [dist_comm] at ht
    simp only [Walk.length_cons] at hp
    have htri := hwu.symm.reachable.dist_triangle_right v
    rw [hw, dist_eq_one_iff_adj.mpr hwu.symm] at htri
    omega

private theorem powerBound (l : ℕ) (hl : 2 ≤ l) (r : ℕ) :
    1 + (l + 1) * (∑ i ∈ Finset.range r, l ^ i) + 2 ≤ 3 * l ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    calc
      _ = (1 + (l + 1) * ∑ i ∈ Finset.range r, l ^ i) + 2 + (l + 1) * l ^ r := by omega
      _ ≤ 3 * l ^ r + (l + 1) * l ^ r := Nat.add_le_add_right ih _
      _ = (3 + (l + 1)) * l ^ r := by ring
      _ ≤ (3 * l) * l ^ r := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * l ^ (r + 1) := by rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  classical
  intro V _ G _ hG d hd v
  let layer (r : ℕ) := Finset.univ.filter fun w => G.dist v w = r
  let children (r : ℕ) (u : V) := (G.neighborFinset u).filter fun w => G.dist v w = r + 1
  have hcover (r : ℕ) : layer (r + 1) ⊆ (layer r).biUnion (children r) := by
    intro w hw
    have hdist : G.dist v w = r + 1 := (Finset.mem_filter.mp hw).2
    obtain ⟨u, hwu, hu⟩ := predecessor hG v w r hdist
    exact Finset.mem_biUnion.mpr ⟨u, by simp [layer, hu], by simp [children, hwu.symm, hdist]⟩
  have hchildren (r : ℕ) (hr : 0 < r) (u : V) (hu : u ∈ layer r) :
      (children r u).card ≤ d - 1 := by
    have hu' : G.dist v u = r := (Finset.mem_filter.mp hu).2
    obtain ⟨w, huw, hw⟩ := predecessor hG v u (r - 1) (by omega)
    have hsub : children r u ⊂ G.neighborFinset u := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro eq
      have hm : w ∈ children r u := eq.symm ▸ (by simpa using huw : w ∈ G.neighborFinset u)
      have hw' := (Finset.mem_filter.mp hm).2
      omega
    have hc := Finset.card_lt_card hsub
    rw [card_neighborFinset_eq_degree, hd u] at hc
    omega
  have hlayers (r : ℕ) (hr : 0 < r) : (layer r).card ≤ d * (d - 1) ^ (r - 1) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hz : r = 0
      · subst r
        have heq : layer 1 = G.neighborFinset v := by
          ext w
          simp [layer, dist_eq_one_iff_adj]
        simp [heq, card_neighborFinset_eq_degree, hd v]
      · have hr' : 0 < r := Nat.pos_of_ne_zero hz
        have hrpred : r - 1 + 1 = r := by omega
        calc
          (layer (r + 1)).card ≤ ((layer r).biUnion (children r)).card :=
            Finset.card_le_card (hcover r)
          _ ≤ ∑ u ∈ layer r, (children r u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ layer r, (d - 1) := Finset.sum_le_sum (hchildren r hr')
          _ = (layer r).card * (d - 1) := by simp
          _ ≤ d * (d - 1) ^ (r - 1) * (d - 1) := Nat.mul_le_mul_right _ (ih hr')
          _ = d * (d - 1) ^ (r + 1 - 1) := by
            rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ, hrpred]
  have hb (r : ℕ) : (reachedVertices G v r).card ≤ 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
    induction r with
    | zero =>
      have heq : reachedVertices G v 0 = {v} := by
        ext w
        simp [reachedVertices, hG.dist_eq_zero_iff, eq_comm]
      simp [heq]
    | succ r ih =>
      have heq : reachedVertices G v (r + 1) = reachedVertices G v r ∪ layer (r + 1) := by
        ext w
        simp [reachedVertices, layer]
        omega
      have hs := hlayers (r + 1) (by omega)
      rw [Nat.add_sub_cancel] at hs
      rw [heq]
      calc
        _ ≤ (reachedVertices G v r).card + (layer (r + 1)).card := Finset.card_union_le _ _
        _ ≤ (1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i) + d * (d - 1) ^ r :=
          Nat.add_le_add ih hs
        _ = _ := by rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_assoc]
  intro r
  refine ⟨hb r, ?_⟩
  intro l M p hl hd' hM hV
  subst d
  have hball : (reachedVertices G v r).card ≤ 3 * M := by
    have h := hb r
    rw [Nat.add_sub_cancel] at h
    exact h.trans (le_trans (by have := powerBound l hl r; omega) (Nat.mul_le_mul_left 3 hM))
  have hMpos : 0 < M := (pow_pos (by omega) _).trans_le hM
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hppos : 0 < p := by
    by_contra! hp
    simp [Nat.eq_zero_of_le_zero hp, hV] at hcard
  rw [hV]
  push_cast
  have hMp : (M : ℝ) ≠ 0 := by positivity
  have hpp : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ (3 * (M : ℝ)) / ((M : ℝ) ^ 2 * p) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hball
    _ = _ := by field_simp
