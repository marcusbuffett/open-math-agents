import OMAStatements.S_mo_306911

open OMA.S_mo_306911
open scoped BigOperators

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  classical
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    apply Ultrafilter.ext
    intro s
    have hs := congrFun h s
    by_cases hu : s ∈ u <;> by_cases hv : s ∈ v <;> simp_all [probability]
  · intro u
    refine ⟨by simp [probability], by simp [probability, show (Set.univ : Set X) ∈ u from Filter.univ_mem], ?_⟩
    intro s t h
    have hd : ¬ (s ∈ u ∧ t ∈ u) := by
      rintro ⟨hs, ht⟩
      apply u.empty_notMem
      simpa [disjoint_iff_inter_eq_empty.mp h] using inter_mem hs ht
    by_cases hs : s ∈ u <;> by_cases ht : t ∈ u <;>
      simp_all [probability, Ultrafilter.union_mem_iff]
  · constructor
    · intro h
      rw [discreteTopology_iff_nhds_ne]
      intro x
      by_contra hn
      let : NeBot (𝓝[({x} : Set X)ᶜ] x) := ⟨hn⟩
      obtain ⟨u, hu⟩ := Ultrafilter.exists_le (𝓝[({x} : Set X)ᶜ] x)
      have he : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) u =
          stoneCechUnit x := by
        rw [ultrafilter_extend_eq_iff, Ultrafilter.coe_map]
        exact (map_mono (hu.trans nhdsWithin_le_nhds)).trans
          (continuous_stoneCechUnit.tendsto x)
      rw [← ultrafilter_extend_pure (stoneCechUnit : X → StoneCech X) x] at he
      have hup := h he
      have hs : ({x} : Set X)ᶜ ∈ u := hu self_mem_nhdsWithin
      simp [hup] at hs
    · intro h
      let : DiscreteTopology X := h
      let r := stoneCechExtend (continuous_of_discreteTopology :
        Continuous (pure : X → Ultrafilter X))
      have hr : r ∘ Ultrafilter.extend (stoneCechUnit : X → StoneCech X) = id := by
        apply Continuous.ext_on
          denseRange_pure (Continuous.comp (continuous_stoneCechExtend _)
            (continuous_ultrafilter_extend _)) continuous_id
        rintro _ ⟨x, rfl⟩
        simp [ultrafilter_extend_pure, stoneCechExtend_stoneCechUnit]
      intro u v huv
      exact (congrFun hr u).symm.trans ((congrArg r huv).trans (congrFun hr v))
