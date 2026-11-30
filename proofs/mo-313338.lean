import OMAStatements.S_mo_313338

open OMA.S_mo_313338 MeasureTheory Filter
open scoped ENNReal MeasureTheory Topology Function symmDiff

private theorem rectangles_pi {Ω : Type} (T : ℝ) (F : ℝ → MeasurableSpace Ω)
    (hF : Monotone F) : IsPiSystem (rectangles T F) := by
  rintro _ ⟨a, b, E, hE, rfl⟩ _ ⟨a', b', E', hE', rfl⟩ _
  refine ⟨max a a', min b b', E ∩ E',
    (hF (le_max_left _ _) E hE).inter (hF (le_max_right _ _) E' hE'), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, max_lt_iff, le_min_iff]
  tauto

private theorem indicator_eq {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : s = t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (c : ℝ) :
    indicatorConstLp 2 hs (measure_ne_top μ s) c =
      indicatorConstLp 2 ht (measure_ne_top μ t) c := by
  subst t
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_313338.main := by
  intro Ω T F hF μ hμ
  classical
  let M : MeasurableSpace (Time T × Ω) := MeasurableSpace.generateFrom (rectangles T F)
  let D := elementary T F μ
  let B := D.topologicalClosure
  have all_ind (s : Set (Time T × Ω)) (hs : MeasurableSet s) (c : ℝ) :
      indicatorConstLp 2 hs (measure_ne_top μ s) c ∈ B := by
    induction s, hs using MeasurableSpace.induction_on_inter rfl (rectangles_pi T F hF) with
    | empty =>
      simp [indicatorConstLp_empty]
    | basic s hs =>
      exact D.le_topologicalClosure (Submodule.subset_span ⟨s, hs, c, rfl⟩)
    | compl s hs ih =>
      have hU : Set.univ ∈ rectangles T F := by
        refine ⟨0, T, Set.univ, MeasurableSet.univ, ?_⟩
        ext x
        exact ⟨fun _ => ⟨x.1.property, Set.mem_univ _⟩, fun _ => Set.mem_univ _⟩
      have hC : Disjoint s sᶜ := disjoint_compl_right
      have hEq : indicatorConstLp 2 hs (measure_ne_top μ s) c +
          indicatorConstLp 2 hs.compl (measure_ne_top μ sᶜ) c =
          indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) c := by
        rw [← indicatorConstLp_disjoint_union _ _ _ _ hC]
        exact indicator_eq (Set.union_compl_self s) _ _ _
      have htop : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) c ∈ B :=
        D.le_topologicalClosure (Submodule.subset_span ⟨Set.univ, hU, c, rfl⟩)
      rw [← hEq] at htop
      simpa using B.sub_mem htop ih
    | iUnion f hf hfm ih =>
      let A (n : ℕ) : Set (Time T × Ω) := Set.accumulate f n
      have ha n : MeasurableSet (A n) :=
        MeasurableSet.biUnion (Set.to_countable _) (fun i _ => hfm i)
      have accum_mem (n : ℕ) : indicatorConstLp 2 (ha n) (measure_ne_top μ (A n)) c ∈ B := by
        induction n with
        | zero =>
          have hA : A 0 = f 0 := Set.accumulate_zero_nat f
          have h_eq : indicatorConstLp 2 (ha 0) (measure_ne_top μ (A 0)) c =
              indicatorConstLp 2 (hfm 0) (measure_ne_top μ (f 0)) c :=
            indicator_eq hA _ _ _
          rw [h_eq]
          exact ih 0
        | succ n ihn =>
          have hu : A (n + 1) = A n ∪ f (n + 1) := Set.accumulate_succ f n
          have hdisj : Disjoint (A n) (f (n + 1)) :=
            Set.disjoint_accumulate hf (Nat.lt_succ_self n)
          rw [indicator_eq hu _ ((ha n).union (hfm (n + 1))) c,
            indicatorConstLp_disjoint_union (ha n) (hfm (n + 1))
              (measure_ne_top μ (A n)) (measure_ne_top μ (f (n + 1))) hdisj]
          exact B.add_mem ihn (ih (n + 1))
      have hsmall : Tendsto (fun n => μ (A n ∆ (⋃ i, f i))) atTop (𝓝 0) := by
        have ht := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
          (μ := μ) (fun i => (hfm i).nullMeasurableSet) hf
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ => zero_le) (fun n => measure_mono ?_)
        intro x hx
        have hsub : A n ⊆ ⋃ i, f i := by
          intro y hy
          obtain ⟨i, _, hi⟩ := Set.mem_accumulate.mp hy
          exact Set.mem_iUnion_of_mem i hi
        rw [symmDiff_of_le hsub] at hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.1
        have hn : n ≤ i := by
          by_contra! h
          exact hx.2 (Set.mem_accumulate.mpr ⟨i, h.le, hi⟩)
        exact Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem hn hi)
      apply D.isClosed_topologicalClosure.mem_of_tendsto
        (tendsto_indicatorConstLp_set (p := 2) (hp := by norm_num)
          (hs := MeasurableSet.iUnion hfm) (hμs := measure_ne_top μ _) (c := c)
          (ht := ha) (hμt := fun _ => measure_ne_top μ _) hsmall)
      exact Filter.Eventually.of_forall accum_mem
  have all_mem (v : Lp ℝ 2 μ) : v ∈ B := by
    apply Lp.induction (p := 2) (μ := μ) (by norm_num) (fun w => w ∈ B) _ _ _ v
    · intro c s hs hμs
      simpa only [Lp.simpleFunc.coe_indicatorConst] using all_ind s hs c
    · intro f g hf hg _ h₁ h₂
      exact B.add_mem h₁ h₂
    · exact D.isClosed_topologicalClosure
  have hd : Dense (D : Set (Lp ℝ 2 μ)) := fun x => all_mem x
  refine ⟨hd, ?_⟩
  intro H _ _ _ J
  have dr : DenseRange D.subtypeL := denseRange_subtype_val.mpr hd
  have hi : IsUniformInducing D.subtypeL := isometry_subtype_coe.isUniformInducing
  let L := J.toContinuousLinearMap.extend D.subtypeL
  have agree (g : D) : L g.val = J g :=
    J.toContinuousLinearMap.extend_eq dr hi g
  let K : Lp ℝ 2 μ →ₗᵢ[ℝ] H :=
    { L.toLinearMap with
      norm_map' := fun x => dr.induction_on x
        (isClosed_eq L.continuous.norm continuous_norm) fun g => by
          change ‖L g.val‖ = ‖g.val‖
          rw [agree, J.norm_map]
          rfl }
  refine ⟨K, agree, ?_⟩
  intro K' hK'
  ext x
  exact dr.induction_on x (isClosed_eq K'.continuous K.continuous)
    (fun g => (hK' g).trans (agree g).symm)
