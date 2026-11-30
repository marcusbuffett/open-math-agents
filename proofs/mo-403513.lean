import OMAStatements.S_mo_403513

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_403513.main := by
  constructor
  · intro Y X _ _ _ _ κ
    constructor
    · intro h
      obtain ⟨f, hf, hmap⟩ := κ.exists_measurable_map_eq_unitInterval
      refine ⟨f, measurable_pi_iff.mpr (fun x => ?_), hf, hmap⟩
      exact hf.comp (measurable_id.prodMk measurable_const)
    · rintro ⟨f, _, hf, hmap⟩
      constructor
      intro y
      rw [← hmap y]
      constructor
      have hfy : Measurable (f y) := hf.comp measurable_prodMk_left
      rw [Measure.map_apply hfy MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let b : Bool → ℝ := fun x => if x then 1 else 0
    let f : Bool → Bool → ℝ := fun _ x => b x
    let g : Bool → Bool → ℝ := fun y x => b (if y then !x else x)
    have hp : IsProbabilityMeasure μ := by
      constructor
      change (2 : ℝ≥0∞)⁻¹ * (Measure.dirac false + Measure.dirac true) Set.univ = 1
      simp only [Measure.add_apply, measure_univ]
      rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
    refine ⟨μ, f, g, hp, Measurable.of_discrete, Measurable.of_discrete, ?_, ?_⟩
    · intro y
      cases y
      · rfl
      · have h₁ : Measurable (f true) := Measurable.of_discrete
        have h₂ : Measurable (g true) := Measurable.of_discrete
        simp only [μ, Measure.map_smul, Measure.map_add _ _ h₁, Measure.map_add _ _ h₂,
          Measure.map_dirac' h₁, Measure.map_dirac' h₂]
        simp [f, g, add_comm]
    · intro heq
      let s : Set (ℝ × ℝ) := {(0, 0)}
      have hl : (fun x => (f false x, f true x)) ⁻¹' s = {false} := by
        ext x
        cases x <;> simp [s, f, b]
      have hr : (fun x => (g false x, g true x)) ⁻¹' s = ∅ := by
        ext x
        cases x <;> simp [s, g, b]
      have h := congrArg (fun (ν : Measure (ℝ × ℝ)) => ν s) heq
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hl, hr] at h
      norm_num [μ, Measure.add_apply] at h
