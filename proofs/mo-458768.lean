import OMAStatements.S_mo_458768
import Mathlib

open OMA.S_mo_458768
open scoped BigOperators

private theorem sum_powers (r : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, r ^ j) = geometric r m := by
  classical
  by_cases hr : r = 1
  · simp [geometric, hr]
  · rw [geometric, if_neg hr]
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hr))).mpr
    exact geom_sum_mul_neg r m

theorem OMA.solution : type_of% @OMA.S_mo_458768.main := by
  intro H β hH hβ _
  let t := term H β
  let r := ratio H β
  have htn (k : ℕ) : 0 ≤ t k := by
    unfold t term
    positivity
  have hrn (k : ℕ) : 0 ≤ r k := by
    unfold r ratio
    positivity
  have hrec (k : ℕ) : t (k + 1) = t k * r k := by
    unfold t r term ratio
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hs : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk, hs]
  have hanti : Antitone r := by
    intro i j hij
    apply Real.rpow_le_rpow (by positivity) _ hβ.le
    exact div_le_div_of_nonneg_left hH (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have upper (n j : ℕ) : t (n + j) ≤ t n * r n ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, hrec, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hanti (Nat.le_add_right n j)) (hrn _) (mul_nonneg (htn n) (pow_nonneg (hrn n) j))
  have lower (n m j : ℕ) (hj : j ≤ m) : t n * r (n + m) ^ j ≤ t (n + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, hrec, pow_succ, ← mul_assoc]
      exact mul_le_mul (ih (Nat.le_of_succ_le hj)) (hanti (Nat.add_le_add_left
        (Nat.le_of_succ_le hj) n)) (hrn _) (htn _)
  have summableTail (n : ℕ) (hn : H < (n : ℝ) + 1) :
      Summable (fun j => t (n + j)) ∧
      (∑' j, t (n + j)) ≤ t n / (1 - r n) := by
    have hr : r n < 1 := by
      change (H / ((n : ℝ) + 1)) ^ β < 1
      have hdiv : H / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hn
      simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by positivity) hdiv hβ
    have hgeom := (summable_geometric_of_lt_one (hrn n) hr).mul_left (t n)
    have hs := Summable.of_nonneg_of_le (fun j => htn (n + j)) (upper n) hgeom
    refine ⟨hs, ?_⟩
    have h := hs.tsum_le_tsum (upper n) hgeom
    rwa [tsum_mul_left, tsum_geometric_of_lt_one (hrn n) hr, ← div_eq_mul_inv] at h
  obtain ⟨N, hN⟩ := exists_nat_gt H
  have hs : Summable t := (summable_nat_add_iff N).mp
    (by simpa [add_comm] using (summableTail N (by linarith)).1)
  refine ⟨hs, ?_, ?_⟩
  · intro n m
    simp only [← sum_powers, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j hj => lower n m j (Finset.mem_range.mp hj).le,
      Finset.sum_le_sum fun j _ => upper n j⟩
  · intro n hn
    rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
    have htail := (summableTail n hn).2
    exact ⟨tsum_nonneg (fun j => htn (j + n)), by simpa [add_comm] using htail⟩
