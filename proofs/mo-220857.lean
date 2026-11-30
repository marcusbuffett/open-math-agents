import OMAStatements.S_mo_220857
import Mathlib

open OMA.S_mo_220857
open scoped NNReal

private theorem separate {n : ℕ} {x y : Euclidean n} {r : ℝ≥0} :
    Disjoint (Metric.closedBall x r) (Metric.closedBall y r) ↔
      2 * (r : ℝ) < dist x y := by
  constructor
  · intro h
    by_contra! hle
    have hx : midpoint ℝ x y ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_midpoint_left]
      norm_num
      linarith
    have hy : midpoint ℝ x y ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, dist_midpoint_right]
      norm_num
      linarith
    exact Set.disjoint_left.mp h hx hy
  · intro h
    exact Metric.closedBall_disjoint_closedBall (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  constructor
  · rintro ⟨T, hc, hd, hr⟩
    refine ⟨T, hc.ge, ?_, ?_⟩
    · intro i hi j hj hne hadj
      exact (not_le_of_gt (separate.mp (hd hi hj hne))) hadj.2
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sup_le_iff.mp hr i hi⟩
  · rintro ⟨U, hc, hind, hnear⟩
    obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hc
    refine ⟨T, hT, ?_, Finset.sup_le_iff.mpr ?_⟩
    · intro i hi j hj hne
      exact separate.mpr (lt_of_not_ge fun hd =>
        hind (hTU hi) (hTU hj) hne ⟨hne, hd⟩)
    · intro i hi
      exact (Finset.mem_filter.mp (hnear (hTU hi))).2
