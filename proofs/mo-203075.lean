import OMAStatements.S_mo_203075

open Set MeasureTheory OMA.S_mo_203075
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hvol
  constructor
  · have hi : (interior (convexHull ℝ V)).Nonempty := by
      by_contra h
      have hfront := (convex_convexHull ℝ V).addHaar_frontier (volume : Measure _)
      rw [frontier, Set.not_nonempty_iff_eq_empty.mp h, sdiff_empty] at hfront
      exact hvol.ne' (measure_mono_null subset_closure hfront)
    obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis (affineSpan_eq_top_of_nonempty_interior hi)
    exact ⟨s, hs, b, hb⟩
  · intro ι _ b hb
    have := b.nonempty
    let K : ℝ := 1 + ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖
    let N : ℝ := Fintype.card ι
    let c := Finset.univ.centroid ℝ b
    have hK : 0 < K := by
      have h := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun j _ =>
        norm_nonneg (LinearMap.toContinuousLinearMap (b.coord j).linear)
      change 0 < 1 + ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖
      linarith
    have hN : 0 < N := by
      change 0 < (Fintype.card ι : ℝ)
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hr : 0 < simplexRadius b := inv_pos.mpr (mul_pos hN hK)
    refine ⟨hr, fun x hx => convexHull_mono hb ?_⟩
    rw [b.convexHull_eq_nonneg_coord]
    intro i
    let l := LinearMap.toContinuousLinearMap (b.coord i).linear
    have hle : ‖l‖ ≤ K := by
      have h := Finset.single_le_sum
        (f := fun j => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      change ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ ≤
        1 + ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖
      linarith
    have hcoord : l (x - c) = b.coord i x - b.coord i c := (b.coord i).linearMap_vsub x c
    have hc : b.coord i c = N⁻¹ := b.coord_apply_centroid (Finset.mem_univ i)
    have hx' : ‖x - c‖ ≤ (N * K)⁻¹ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, c, N, K, simplexRadius] using hx
    have hbound : |b.coord i x - b.coord i c| ≤ N⁻¹ := calc
      |b.coord i x - b.coord i c| = ‖l (x - c)‖ := by rw [hcoord, Real.norm_eq_abs]
      _ ≤ ‖l‖ * ‖x - c‖ := l.le_opNorm _
      _ ≤ K * (N * K)⁻¹ := mul_le_mul hle hx' (norm_nonneg _) hK.le
      _ = N⁻¹ := by field_simp [hN.ne', hK.ne']
    have h := (abs_le.mp hbound).1
    change 0 ≤ b.coord i x
    rw [hc] at h
    linarith
