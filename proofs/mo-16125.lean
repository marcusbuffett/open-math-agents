import OMAStatements.S_mo_16125
import Mathlib

open OMA.S_mo_16125
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  classical
  intro s hs w _ bins n entropy
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hs.card_pos
  have hc (k : ℤ) (hk : k ∈ bins) : 0 < count s w k := by
    obtain ⟨x, hx, hbin⟩ := Finset.mem_image.mp hk
    unfold count
    exact_mod_cast Finset.card_pos.mpr
      (show (s.filter (fun y => bin w y = k)).Nonempty from
        ⟨x, Finset.mem_filter.mpr ⟨hx, hbin⟩⟩)
  have hle (k : ℤ) : count s w k ≤ n := by
    dsimp [count, n]
    exact_mod_cast Finset.card_filter_le s (fun x => bin w x = k)
  have hsum : ∑ k ∈ bins, count s w k = n := by
    dsimp only [count, n]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := s) (t := bins)
      (f := bin w) (fun x hx => Finset.mem_image_of_mem _ hx)).symm
  have hform : entropy = Real.log n -
      (∑ k ∈ bins, count s w k * Real.log (count s w k)) / n := by
    change -(∑ k ∈ bins, (count s w k / n) * Real.log (count s w k / n)) = _
    rw [Finset.sum_congr rfl (fun k hk => Real.log_div (hc k hk).ne' hn.ne' ▸
      show (count s w k / n) * (Real.log (count s w k) - Real.log n) =
        (count s w k * Real.log (count s w k) - count s w k * Real.log n) / n by ring)]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    field_simp
    ring
  refine ⟨hform, ?_, ?_⟩
  · apply neg_nonneg.mpr
    exact Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (hc k hk).le hn.le)
      (Real.log_nonpos (div_pos (hc k hk) hn).le ((div_le_one hn).mpr (hle k)))
  · rw [hform]
    apply sub_le_self
    apply div_nonneg _ hn.le
    apply Finset.sum_nonneg
    intro k hk
    apply mul_nonneg (hc k hk).le (Real.log_nonneg _)
    obtain ⟨x, hx, hbin⟩ := Finset.mem_image.mp hk
    unfold count
    have hpos : 0 < (s.filter (fun y => bin w y = k)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hbin⟩⟩
    exact_mod_cast hpos
