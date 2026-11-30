import OMAStatements.S_mo_218935

open Filter MeasureTheory
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_218935.main := by
  intro n K hK
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hz : K.closure.Pointed := by
    obtain ⟨x, hx⟩ := hK
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      simp [closure_Ioi]
    have hcont : Continuous (fun a : ℝ => a • x) := continuous_id.smul continuous_const
    change (0 : E) ∈ closure (K : Set E)
    simpa only [zero_smul] using map_mem_closure hcont hzero
      (fun a ha => K.smul_mem (show 0 < a from ha) hx)
  let L := K.closure.toPointedCone hz
  have hL : (L : Set E) = closure (K : Set E) := rfl
  let _ : Nonempty L := ⟨⟨0, L.zero_mem⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq L
  let points (m : ℕ) : Finset E := (Finset.range (m + 1)).image (fun i => (u i : E))
  let cones (m : ℕ) := PointedCone.hull ℝ (points m : Set E)
  have hpoints (m : ℕ) : (points m : Set E) ⊆ L := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (u i).property
  refine ⟨cones, ?_, fun m => ⟨points m, rfl⟩, ?_, ?_⟩
  · intro m k hmk
    apply Submodule.span_mono
    exact Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono (by omega)))
  · rw [← hL]
    apply Set.Subset.antisymm
    · apply closure_minimal _ (hL ▸ isClosed_closure)
      apply Set.iUnion_subset
      intro m
      exact Submodule.span_le.mpr (hpoints m)
    · intro x hx
      let y : L := ⟨x, hx⟩
      have hy : y ∈ closure (Set.range u) := hu y
      refine map_mem_closure continuous_subtype_val hy ?_
      rintro _ ⟨i, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, PointedCone.subset_hull ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  · intro f _ _
    have hn (m : ℕ) : (∫ x in frontier (cones m : Set E), f x) = 0 := by
      rw [Measure.restrict_eq_zero.mpr ((cones m).convex.addHaar_frontier volume),
        integral_zero_measure]
    have hk : (∫ x in frontier (K : Set E), f x) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (K.convex.addHaar_frontier volume), integral_zero_measure]
    change Tendsto (fun m => ∫ x in frontier (cones m : Set E), f x) atTop
      (𝓝 (∫ x in frontier (K : Set E), f x))
    rw [show (fun m => ∫ x in frontier (cones m : Set E), f x) = fun _ => 0 from funext hn, hk]
    exact tendsto_const_nhds
