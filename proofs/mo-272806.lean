import OMAStatements.S_mo_272806


open MeasureTheory ProbabilityTheory unitInterval SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  classical
  intro V hV H p
  let μ := setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p
  let f : Set (Sym2 V) → SimpleGraph V := fun s => fromEdgeSet (s ∪ H.edgeSet)
  let g : SimpleGraph V → Set (Sym2 V) := fun G => G.edgeSet \ H.edgeSet
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g :=
    (measurable_of_countable (fun s : Set (Sym2 V) => s \ H.edgeSet)).comp measurable_edgeSet
  have hH : ∀ s, H ≤ f s := by
    intro s
    change H ≤ fromEdgeSet (s ∪ H.edgeSet)
    rw [le_fromEdgeSet_iff]
    exact Set.subset_union_right
  refine ⟨μ.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · have hm : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
      convert measurable_edgeSet (t := {s | H.edgeSet ⊆ s})
        ((Set.to_countable _).measurableSet) using 1
      ext G
      exact edgeSet_subset_edgeSet.symm
    exact (ae_map_iff hf.aemeasurable hm).mpr (Filter.Eventually.of_forall hH)
  · rw [Measure.map_map hg hf]
    have hcomp : g ∘ f =ᵐ[μ] id := by
      filter_upwards [setBernoulli_ae_subset (u := Sym2.diagSetᶜ \ H.edgeSet) (p := p)] with s hs
      change (fromEdgeSet (s ∪ H.edgeSet)).edgeSet \ H.edgeSet = s
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Set.mem_union]
      constructor
      · tauto
      · intro he
        have hfree := hs he
        exact ⟨⟨Or.inl he, hfree.1⟩, hfree.2⟩
    rw [Measure.map_congr hcomp, Measure.map_id]
