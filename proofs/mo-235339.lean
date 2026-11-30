import OMAStatements.S_mo_235339

open OMA.S_mo_235339
open scoped BigOperators

open Set
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro M n c smooth
  let _ := c.toTopologicalSpace
  let _ := c.toChartedSpace
  refine ⟨?_, ?_⟩
  · apply isManifold_of_contDiffOn
    intro e f he hf
    change e ∈ (⋃ (g) (hg : g ∈ c.atlas), {c.openPartialHomeomorph g hg}) at he
    change f ∈ (⋃ (g) (hg : g ∈ c.atlas), {c.openPartialHomeomorph g hg}) at hf
    simp only [mem_iUnion, mem_singleton_iff] at he hf
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨b, hb, rfl⟩ := hf
    simpa [ChartedSpaceCore.openPartialHomeomorph] using smooth a b ha hb
  · constructor
    · intro h x y hxy
      obtain ⟨A, B, hA, hB, hx, hy, hd⟩ := t2_separation hxy
      let e := c.openPartialHomeomorph (c.chartAt x) (c.chart_mem_atlas x)
      let f := c.openPartialHomeomorph (c.chartAt y) (c.chart_mem_atlas y)
      have he : x ∈ e.source := c.mem_chart_source x
      have hf : y ∈ f.source := c.mem_chart_source y
      have hu := e.isOpen_image_of_subset_source (hA.inter e.open_source) inter_subset_right
      have hv := f.isOpen_image_of_subset_source (hB.inter f.open_source) inter_subset_right
      refine ⟨e '' (A ∩ e.source), f '' (B ∩ f.source), hu, hv,
        mem_image_of_mem _ ⟨hx, he⟩, mem_image_of_mem _ ⟨hy, hf⟩, ?_⟩
      apply hd.mono
      · rintro z ⟨⟨z', hz', eq⟩, hz⟩
        exact e.injOn hz'.2 hz eq ▸ hz'.1
      · rintro z ⟨⟨z', hz', eq⟩, hz⟩
        exact f.injOn hz'.2 hz eq ▸ hz'.1
    · intro h
      constructor
      intro x y hxy
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := h x y hxy
      let e := c.openPartialHomeomorph (c.chartAt x) (c.chart_mem_atlas x)
      let f := c.openPartialHomeomorph (c.chartAt y) (c.chart_mem_atlas y)
      exact ⟨_, _, e.isOpen_inter_preimage hU, f.isOpen_inter_preimage hV,
        ⟨c.mem_chart_source x, hx⟩, ⟨c.mem_chart_source y, hy⟩,
        by
          change Disjoint ((c.chartAt x).source ∩ (c.chartAt x) ⁻¹' U)
            ((c.chartAt y).source ∩ (c.chartAt y) ⁻¹' V)
          simpa only [inter_comm] using hd⟩
