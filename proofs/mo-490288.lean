import OMAStatements.S_mo_490288

open MeasureTheory Set Filter
open scoped Topology ENNReal
open OMA.S_mo_490288

theorem OMA.solution : type_of% @OMA.S_mo_490288.main := by
  intro d μ w hw ν hprob htight
  let : MeasurableSpace (Path d) := borel (Path d)
  let : BorelSpace (Path d) := ⟨rfl⟩
  let weight (x : Path d) := ENNReal.ofReal (w x)
  have hmw : Measurable weight := w.continuous.measurable.ennreal_ofReal
  have hwpos (x : Path d) : weight x ≠ 0 := (ENNReal.ofReal_pos.mpr (hw x)).ne'
  have hwfin (x : Path d) : weight x ≠ ∞ := ENNReal.ofReal_ne_top
  let P (n : ℕ) : ProbabilityMeasure (Path d) := ⟨ν n, hprob n⟩
  have hT : IsTightMeasureSet
      {((p : ProbabilityMeasure (Path d)) : Measure (Path d)) | p ∈ range P} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε he
    obtain ⟨K, hK, hν⟩ := htight ε he
    exact ⟨K, hK, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hν n⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨p, _, φ, hφ, hp⟩ := hcompact.isSeqCompact.subseq_of_frequently_in
    (Eventually.of_forall (fun n => subset_closure (mem_range_self n))).frequently
  let ρ : Measure (Path d) := (p : Measure (Path d)).withDensity (fun x => (weight x)⁻¹)
  have hρ : SigmaFinite ρ :=
    SigmaFinite.withDensity_of_ne_top' fun x => ENNReal.inv_ne_top.mpr (hwpos x)
  refine ⟨ρ, φ, hρ, hφ, ?_⟩
  intro f hf
  let g : C(Path d, ℝ) :=
    ⟨fun x => f x / w x, f.continuous.div w.continuous fun x => (hw x).ne'⟩
  have hg : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
    rcases hf with hf | hf
    · have hsupport : HasCompactSupport g := by
        apply HasCompactSupport.of_support_subset_isCompact hf
        intro x hx
        apply subset_tsupport
        intro hx0
        exact hx (show f x / w x = 0 by rw [hx0, zero_div])
      exact hsupport.exists_bound_of_continuous g.continuous
    · exact hf
  obtain ⟨C, hC⟩ := hg
  let b := BoundedContinuousFunction.mkOfBound g (C + C) fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hC x) (hC y))
  have hintegral (η : Measure (Path d)) :
      (∫ x, f x ∂η.withDensity (fun x => (weight x)⁻¹)) = ∫ x, b x ∂η := by
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => (weight x)⁻¹) hmw.inv
      (Eventually.of_forall fun x => (ENNReal.inv_ne_top.mpr (hwpos x)).lt_top)]
    congr 1
    funext x
    change (weight x)⁻¹.toReal • f x = g x
    rw [ENNReal.toReal_inv]
    simp [g, weight, (hw x).le, div_eq_mul_inv, mul_comm]
  have hμ (n : ℕ) :
      ((P n : Measure (Path d)).withDensity (fun x => (weight x)⁻¹)) = μ n := by
    change ((μ n).withDensity weight).withDensity (fun x => (weight x)⁻¹) = μ n
    exact withDensity_inv_same hmw (Eventually.of_forall hwpos) (Eventually.of_forall hwfin)
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp b
  simpa only [Function.comp_apply, ← hintegral, hμ, ρ] using hlim
