import OMAStatements.S_mo_395864
import Mathlib

open OMA.S_mo_395864

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp
  · intro v hv hb
    have hv' : ‖v‖ = 1 := by simpa [dist_zero_right] using hv
    obtain ⟨b, hb⟩ := hb
    let s : ℝ := max b 0 + 1
    have hs : 0 < s := by dsimp [s]; positivity
    have hmem : s ∈ {s : ℝ | 0 < s ∧ dist (s • v) (0 : Plane) = s} := by
      refine ⟨hs, ?_⟩
      simp [dist_zero_right, norm_smul, hv', abs_of_pos hs]
    exact (not_lt_of_ge (hb hmem)) ((le_max_left b 0).trans_lt (lt_add_one _))
