import OMAStatements.S_mo_389304

open OMA.S_mo_389304
open scoped BigOperators

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M hzero hadd _ hM
  have upper (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ M * ‖x‖ :=
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg x))
  have bounded (x : X) : BddAbove (Set.range fun t : ℝ≥0 => ‖T t x‖) :=
    ⟨M * ‖x‖, Set.forall_mem_range.mpr (upper x)⟩
  have point_le (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ orbitNorm T x :=
    le_ciSup (bounded x) t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ciSup_le (upper x)⟩
    simpa [hzero] using point_le x 0
  · intro x y
    refine ciSup_le fun t => ?_
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (point_le x t) (point_le y t))
  · intro a x
    simp only [orbitNorm, map_smul, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg a) _).symm
  · intro t x
    refine ciSup_le fun s => ?_
    simpa only [hadd, ContinuousLinearMap.comp_apply] using point_le x (s + t)
  · intro p hp hcon x
    exact ciSup_le fun t => (hp (T t x)).trans (hcon t x)
