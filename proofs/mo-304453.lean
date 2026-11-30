import OMAStatements.S_mo_304453
import Mathlib

open MeasureTheory Filter OMA.S_mo_304453
open scoped ENNReal

private theorem derivative_iff {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (hac : μ ≪ ν) :
    BoundedDerivative μ ν ↔ Dominated μ ν := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    calc
      μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
      _ ≤ ν.withDensity (fun _ => (C : ℝ≥0∞)) := withDensity_mono hC
      _ = _ := withDensity_const _
  · rintro ⟨C, hC⟩
    refine ⟨C, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) ?_⟩
    intro s hs _
    calc
      _ ≤ μ s := Measure.setLIntegral_rnDeriv_le s
      _ ≤ ((C : ℝ≥0∞) • ν) s := hC s
      _ = _ := by rw [← withDensity_const, withDensity_apply _ hs]

private theorem dominated_trans {X : Type*} [MeasurableSpace X] {μ ν ξ : Measure X}
    (hμν : Dominated μ ν) (hνξ : Dominated ν ξ) : Dominated μ ξ := by
  obtain ⟨A, hA⟩ := hμν
  obtain ⟨B, hB⟩ := hνξ
  refine ⟨A * B, fun s => (hA s).trans ?_⟩
  simp only [ENNReal.coe_mul, Measure.smul_apply, smul_eq_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB s) zero_le

private theorem dominated_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {μ ν : Measure X} (h : Dominated μ ν) :
    Dominated (μ.map f) (ν.map f) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  rw [← Measure.map_smul _ _]
  exact Measure.map_mono hC hf

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hac hac' hμ hμ' hν hν'
  refine ⟨derivative_iff ν _ hac, ?_⟩
  rw [derivative_iff ν _ hac, derivative_iff ν' _ hac']
  exact ⟨fun h => dominated_trans hν' (dominated_trans h (dominated_map hf hμ)),
    fun h => dominated_trans hν (dominated_trans h (dominated_map hf hμ'))⟩
