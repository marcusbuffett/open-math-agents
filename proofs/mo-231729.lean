import OMAStatements.S_mo_231729

open OMA.S_mo_231729
open scoped BigOperators

open Filter MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Topology

private theorem measurable_feature {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {k : X → E} (hspan : Dense (Submodule.span ℝ (range k) : Set E))
    {K : X × X → ℝ} (hK : ∀ x y, K (x, y) = ⟪k x, k y⟫)
    (hKm : Measurable K) : Measurable k := by
  have hm (v : E) (hv : v ∈ Submodule.span ℝ (range k)) :
      Measurable (fun x => ⟪v, k x⟫) := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, rfl⟩ := hv
      simp_rw [← hK]
      exact hKm.comp (measurable_const.prodMk measurable_id)
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [inner_add_left] using ihx.fun_add ihy
    | smul c x hx ih => simpa only [real_inner_smul_left] using measurable_const.fun_mul ih
  have hmall (v : E) : Measurable (fun x => ⟪v, k x⟫) := by
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (hspan v)
    apply measurable_of_tendsto_metrizable (fun n => hm (s n) (hs n))
    apply tendsto_pi_nhds.2
    intro x
    exact ((continuous_id.inner continuous_const).tendsto v).comp ht
  have hdist (v : E) : Measurable (fun x => dist (k x) v) := by
    have hdiag : Measurable (fun x => K (x,x)) :=
      hKm.comp (measurable_id.prodMk measurable_id)
    have hform (x : X) :
        dist (k x) v = Real.sqrt (K (x,x) - 2 * ⟪v, k x⟫ + ‖v‖ ^ 2) := by
      rw [dist_eq_norm, hK, real_inner_self_eq_norm_sq, real_inner_comm (k x) v, ← norm_sub_sq_real]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simp_rw [hform]
    exact Real.continuous_sqrt.measurable.comp
      ((hdiag.sub (measurable_const.mul (hmall v))).add measurable_const)
  let balls : Set (Set E) := {s | ∃ (v : E) (r : ℝ), s = Metric.ball v r}
  have hbasic : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨v, r, rfl⟩
      exact Metric.isOpen_ball
    · intro v s hv hs
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs v hv
      exact ⟨Metric.ball v r, ⟨v, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  change @Measurable X E _ _ k
  rw [BorelSpace.measurable_eq (α := E), hbasic.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro s ⟨v, r, rfl⟩
  exact measurableSet_lt (hdist v) measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  intro X E _ _ _ _ _ _ _ k hspan K hK hKm hbd
  obtain ⟨M, hM⟩ := hbd
  have hk := measurable_feature hspan hK hKm
  have kk {μ : Measure X} [IsFiniteMeasure μ] : Integrable k μ := by
    refine Integrable.of_bound hk.aestronglyMeasurable (Real.sqrt (max M 0)) (ae_of_all _ fun x => ?_)
    have h : ‖k x‖ ^ 2 ≤ max M 0 := by
      calc
        _ = K (x,x) := by rw [hK, real_inner_self_eq_norm_sq]
        _ ≤ |K (x,x)| := le_abs_self _
        _ ≤ M := hM _
        _ ≤ _ := le_max_left _ _
    exact (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).2 h
  have kint {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable K (μ.prod ν) :=
    Integrable.of_bound hKm.aestronglyMeasurable M (ae_of_all _ fun p => by
      simpa only [Real.norm_eq_abs] using hM p)
  have innerK {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      ⟪∫ x, k x ∂μ, ∫ y, k y ∂ν⟫ = ∫ p, K p ∂(μ.prod ν) := by
    rw [integral_prod K kint, real_inner_comm, ← integral_inner kk]
    congr 1
    funext x
    rw [real_inner_comm, ← integral_inner kk]
    simp_rw [hK]
  have row (v : Measure X) [IsFiniteMeasure v] (x : X) :
      (∫ y, K (x,y) ∂v) = ⟪k x, ∫ y, k y ∂v⟫ := by
    simp_rw [hK]
    exact integral_inner kk _
  have col (v : Measure X) [IsFiniteMeasure v] (w : E) :
      (∫ x, ⟪k x, w⟫ ∂v) = ⟪∫ x, k x ∂v, w⟫ := by
    simpa only [real_inner_comm _ w] using (integral_inner (𝕜 := ℝ) (μ := v) kk w)
  refine ⟨fun _ => ⟨kk, kk⟩, fun μ ν => ⟨?_, ?_⟩⟩
  · unfold signedIntegral
    simp_rw [row, ← inner_sub_right, col]
    rw [inner_sub_left]
  · unfold signedIntegral signedProductIntegral
    simp_rw [row]
    rw [integral_sub (kk.inner_const _) (kk.inner_const _),
      integral_sub (kk.inner_const _) (kk.inner_const _)]
    simp_rw [col, innerK]
