import OMAStatements.S_mo_386352
import Mathlib

open OMA.S_mo_386352

open Finset

private theorem mask_card (m : ℕ) : Fintype.card (Mask m) = 2 ^ m := by
  simp [Mask, Fintype.card_finset]

private theorem sum_powerset_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ x ∈ s.powerset, x.powerset.card = 3 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hnot : ∀ x ∈ s.powerset, a ∉ x :=
      fun x hx hax => ha ((mem_powerset.mp hx) hax)
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro x hx y hy h
      have hh := congrArg (erase · a) h
      simpa [erase_insert, hnot x hx, hnot y hy, erase_eq_of_notMem] using hh
    have hd : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
      exact hnot _ hx (mem_insert_self _ _)
    rw [powerset_insert, sum_union hd, sum_image hinj, ih, card_insert_of_notMem ha, pow_succ]
    have he : ∀ x ∈ s.powerset, (insert a x).powerset.card = x.powerset.card * 2 := by
      intro x hx
      rw [card_powerset, card_insert_of_notMem (hnot x hx), pow_succ, card_powerset]
    rw [sum_congr rfl he, ← sum_mul, ih]
    omega

private theorem operations_eq (m k : ℕ) :
    operations m k = 2 ^ k * 3 ^ m + 2 ^ m * 3 ^ k := by
  have h (l : ℕ) : ∑ s : Mask l, s.powerset.card = 3 ^ l := by
    have he : (univ : Finset (Mask l)) = (univ : Finset (Fin l)).powerset := by ext; simp
    rw [he, sum_powerset_card]
    simp
  unfold operations
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, h, mask_card, Nat.cast_id]

theorem OMA.solution : type_of% @OMA.S_mo_386352.main := by
  intro n
  let k := n / 2
  let r := n % 2
  have hn : n = k + k + r := by dsimp [k, r]; omega
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  refine ⟨k + r, k, by omega, ?_, ?_, ?_⟩
  · intro f y
    unfold emit row zeta
    rw [Finset.sum_product, Finset.sum_comm]
  · rw [operations_eq]
    push_cast
    have h : (6 : ℝ) ^ k ≤ ((5 / 2 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [hn, ← two_mul k, pow_add (5 / 2 : ℝ) (2 * k) r, pow_mul]
    have he : (2 : ℝ) ^ k * 3 ^ k = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rcases hr with hr | hr <;> rw [hr] <;> simp only [pow_add, pow_zero, pow_one, mul_one]
    · rw [he]
      linarith [pow_nonneg (by norm_num : 0 ≤ ((5 / 2 : ℝ) ^ 2)) k]
    · calc
        (2 : ℝ) ^ k * (3 ^ k * 3) + 2 ^ k * 2 * 3 ^ k = 5 * 6 ^ k := by rw [← he]; ring
        _ ≤ 3 * (((5 / 2 : ℝ) ^ 2) ^ k * (5 / 2)) := by
          nlinarith [pow_nonneg (by norm_num : 0 ≤ (6 : ℝ)) k]
  · rw [cells, mask_card]
    push_cast
    rw [hn, ← two_mul k, pow_add, pow_mul]
    have h : (2 : ℝ) ^ k ≤ ((3 / 2 : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
