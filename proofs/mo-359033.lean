import OMAStatements.S_mo_359033

open MeasureTheory OMA.S_mo_359033
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_359033.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _
  let c : X × Y → ℝ≥0∞ := fun z => min 1 (Metric.infEDist z π.support)
  have hc : Continuous c := continuous_const.min Metric.continuous_infEDist
  have hz (z : X × Y) : c z = 0 ↔ z ∈ π.support := by
    have hm : z ∈ closure π.support ↔ Metric.infEDist z π.support = 0 :=
      Metric.mem_closure_iff_infEDist_zero
    rw [π.isClosed_support.closure_eq] at hm
    change min 1 (Metric.infEDist z π.support) = 0 ↔ z ∈ π.support
    rw [hm]
    simp
  have costZero (γ : Measure (X × Y)) :
      (∫⁻ z, c z ∂γ) = 0 ↔ γ π.supportᶜ = 0 := by
    rw [lintegral_eq_zero_iff hc.measurable]
    change (∀ᵐ z ∂γ, c z = 0) ↔ γ π.supportᶜ = 0
    simp only [hz, ae_iff]
    rfl
  have hπ : (∫⁻ z, c z ∂π) = 0 := (costZero π).2 π.measure_compl_support
  refine ⟨c, hc, fun _ => min_le_left _ _, hz, ?_⟩
  intro γ _
  rw [hπ]
  exact ⟨zero_le, costZero γ⟩
