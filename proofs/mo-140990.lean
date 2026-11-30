import OMAStatements.S_mo_140990

open Set Filter QuotientGroup
open scoped Topology

private theorem representatives {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (N : Subgroup G) :
    CompactSpace (G ⧸ N) ↔ ∃ K : Set G, IsCompact K ∧
      ∀ g : G, ∃ k ∈ K, k⁻¹ * g ∈ N := by
  constructor
  · intro h
    let : CompactSpace (G ⧸ N) := h
    choose U hUc hUm using (fun g : G => exists_compact_mem_nhds g)
    let π : G → G ⧸ N := QuotientGroup.mk
    have hopen (g : G) : IsOpen (π '' interior (U g)) :=
      QuotientGroup.isOpenMap_coe _ isOpen_interior
    have hcover : (Set.univ : Set (G ⧸ N)) ⊆ ⋃ g, π '' interior (U g) := by
      intro z _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      exact mem_iUnion.mpr ⟨g, mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hUm g))⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
    refine ⟨⋃ g ∈ t, U g, t.isCompact_biUnion (fun i _ => hUc i), ?_⟩
    intro g
    obtain ⟨i, hi, k, hk, he⟩ := mem_iUnion₂.mp (ht (mem_univ (π g)))
    exact ⟨k, mem_iUnion₂.mpr ⟨i, hi, interior_subset hk⟩, QuotientGroup.eq.mp he⟩
  · rintro ⟨K, hK, h⟩
    have he : QuotientGroup.mk (s := N) '' K = Set.univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨k, hk, hkg⟩ := h g
      exact ⟨k, hk, QuotientGroup.eq.mpr hkg⟩
    exact ⟨he ▸ hK.image QuotientGroup.continuous_mk⟩

theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  constructor
  · intro G _ _ _ _ H
    constructor
    · rintro ⟨N, hN, hNH, hC⟩
      let : N.Normal := hN
      obtain ⟨K, hK, hrep⟩ := (representatives N).mp hC
      refine ⟨K, hK, fun g => ?_⟩
      obtain ⟨k, hk, hkg⟩ := hrep g
      exact ⟨k, hk, fun x => hNH (hN.conj_mem _ hkg x)⟩
    · rintro ⟨K, hK, hrep⟩
      exact ⟨H.normalCore, inferInstance, H.normalCore_le,
        (representatives H.normalCore).mpr ⟨K, hK, hrep⟩⟩
  · let G := Equiv.Perm (Fin 3) × Multiplicative ℤ
    let T : TopologicalSpace G := ⊥
    let : TopologicalSpace G := T
    let : DiscreteTopology G := ⟨rfl⟩
    let N : Subgroup G := (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker
    refine ⟨G, inferInstance, T, inferInstance, inferInstance, ?_, ?_,
      N, inferInstance, ?_, ?_⟩
    · intro h
      let : CompactSpace G := h
      have hf : Finite G := finite_of_compact_of_discrete
      have : Finite ℤ := Finite.of_injective (fun z : ℤ => (1, Multiplicative.ofAdd z) : ℤ → G)
        (fun _ _ he => congrArg (fun g : G => g.2.toAdd) he)
      exact not_finite ℤ
    · let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      refine ⟨(x, 1), (y, 1), fun h => ?_⟩
      have he := congrArg (fun g : G => g.1 0) h
      have hne : (x * y) 0 ≠ (y * x) 0 := by decide
      exact hne he
    · intro h
      let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hx : (x, 1) ∈ N := h ▸ Subgroup.mem_top _
      have hx' : x 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
        congrArg (fun w : Equiv.Perm (Fin 3) => w 0) (show x = 1 from hx)
      simp [x] at hx'
    · apply (representatives N).mpr
      let K : Set G := Set.range fun x : Equiv.Perm (Fin 3) => (x, 1)
      refine ⟨K, (Set.finite_range _).isCompact, fun g => ?_⟩
      refine ⟨(g.1, 1), ⟨g.1, rfl⟩, ?_⟩
      change g.1⁻¹ * g.1 = 1
      exact inv_mul_cancel _
