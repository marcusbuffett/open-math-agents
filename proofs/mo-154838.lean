import OMAStatements.S_mo_154838

open OMA.S_mo_154838 Filter UniformSpace
open scoped Pointwise Uniformity Topology

theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G I _ nonempty V hsep hinter hnormal
  let B : GroupFilterBasis G :=
    { sets := Set.range fun i => (V i : Set G)
      nonempty := Set.range_nonempty _
      inter_sets := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := hinter i j
        exact ⟨_, ⟨k, rfl⟩, by change (V k : Set G) ⊆ _; rw [hk]; exact Set.Subset.rfl⟩
      one' := by
        rintro _ ⟨i, rfl⟩
        exact (V i).one_mem
      mul' := by
        rintro _ ⟨i, rfl⟩
        refine ⟨_, ⟨i, rfl⟩, ?_⟩
        intro _ h
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
        exact (V i).mul_mem hx hy
      inv' := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, fun _ hx => (V i).inv_mem hx⟩
      conj' := by
        rintro a _ ⟨i, rfl⟩
        obtain ⟨j, hj, hji⟩ := hnormal i
        exact ⟨_, ⟨j, rfl⟩, fun x hx => hji (hj.conj_mem x hx a)⟩ }
  let : TopologicalSpace G := B.topology
  have : IsTopologicalGroup G := B.isTopologicalGroup
  let U := IsTopologicalGroup.rightUniformSpace G
  let : UniformSpace G := U
  have : T2Space G := (B.t2Space_iff_sInter_subset rfl).mpr (by
    intro g hg
    exact Set.mem_singleton_iff.mpr (hsep g fun i => Set.mem_sInter.mp hg _ ⟨i, rfl⟩))
  have hb : (𝓤 G).HasBasis (fun _ : I => True) (entourage ∘ V) := by
    change (Filter.comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G))).HasBasis _ _
    have h := B.nhds_one_hasBasis.comap (fun p : G × G => p.2 * p.1⁻¹)
    refine ⟨fun s => h.mem_iff.trans ?_⟩
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, trivial, hi⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩
  refine ⟨U, inferInstance, hb, Completion.isUniformEmbedding_coe _,
    Completion.denseRange_coe, ?_, ?_⟩
  · intro u
    rw [hb.cauchySeq_iff]
    simpa only [true_implies, Function.comp_apply, entourage, Set.mem_ofPred_eq]
      using (show (∀ i, ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n → u n * (u m)⁻¹ ∈ V i) ↔ _ from by
        constructor
        · intro h i
          obtain ⟨N, hN⟩ := h i
          exact ⟨N, fun m n hm hn => hN m hm n hn⟩
        · intro h i
          obtain ⟨N, hN⟩ := h i
          exact ⟨N, fun m hm n hn => hN m n hm hn⟩)
  · intro u hu
    exact cauchySeq_tendsto_of_complete ((Completion.uniformContinuous_coe G).comp_cauchySeq hu)
