import OMAStatements.S_mo_349136

open OMA.S_mo_349136
open scoped BigOperators

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem diff_le_one {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) :
    |μ.real A - ν.real A| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),
    measureReal_nonneg (μ := ν) (s := A), measureReal_le_one (μ := μ) (s := A),
    measureReal_le_one (μ := ν) (s := A)]

private theorem event_le_tv {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tv μ ν := by
  refine le_ciSup (f := fun S : {s : Set X // MeasurableSet s} => |μ.real S - ν.real S|) ?_ (⟨A, hA⟩ : {s : Set X // MeasurableSet s})
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact diff_le_one (μ := μ) (ν := ν) (s : Set X)

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro X _ _ _ _ _ ε δ hε hδ hδ1
  classical
  let a : ℝ≥0∞ := ENNReal.ofReal (1-δ)
  let b : ℝ≥0∞ := ENNReal.ofReal δ
  let p : X := Classical.choice ‹Nonempty X›
  let P : Measure X := Measure.dirac p
  let K : Kernel X X :=
    ⟨fun x => a • Measure.dirac x + b • P, by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact (measurable_const.mul (Kernel.id.measurable_coe hA)).add measurable_const⟩
  have ha : 0 ≤ 1 - δ := by linarith
  have hab : a + b = 1 := by
    change ENNReal.ofReal (1-δ) + ENNReal.ofReal δ = 1
    rw [← ENNReal.ofReal_add ha hδ, sub_add_cancel, ENNReal.ofReal_one]
  have hK (x : X) : K x = a • Measure.dirac x + b • P := rfl
  have hmix (μ : Measure X) [IsProbabilityMeasure μ] :
      K ∘ₘ μ = a • μ + b • P := by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable]
    simp only [hK, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hm : Measurable (fun x : X => Measure.dirac x A) := Kernel.id.measurable_coe hA
    have hma : Measurable (fun x : X => a * Measure.dirac x A) := measurable_const.mul hm
    rw [lintegral_add_left hma, lintegral_const_mul _ hm,
      lintegral_const, measure_univ, mul_one]
    have he : (∫⁻ x, Measure.dirac x A ∂μ) = μ A := by
      change (∫⁻ x, Kernel.id x A ∂μ) = μ A
      rw [← Measure.bind_apply hA Kernel.id.aemeasurable, Measure.id_comp]
    rw [he]
  have hreal (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) :
      (a • μ + b • P).real A = (1-δ) * μ.real A + δ * P.real A := by
    simp only [measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hδ]
  refine ⟨K, ⟨fun x => ⟨?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hK]
    simpa using hab
  · intro x
    have hm : MeasurableSet {y : X | ε < dist y x} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.measurableSet
    rw [hK, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' x hm, Set.indicator_of_notMem (by simpa using hε.le), mul_zero, zero_add]
    simpa [b] using mul_le_mul_right (prob_le_one (μ := P)) b
  · intro μ ν _ _
    rw [hmix, hmix]
    apply ciSup_le
    intro A
    rw [hreal, hreal, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (event_le_tv (μ := μ) (ν := ν) (A : Set X) A.property) ha
  · intro x y
    rw [hK, hK]
    apply ciSup_le
    intro A
    rw [hreal, hreal, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ha]
    simpa using mul_le_mul_of_nonneg_left
      (diff_le_one (μ := Measure.dirac x) (ν := Measure.dirac y) (A : Set X)) ha
  · rintro rfl
    refine ⟨id, measurable_id, ?_, fun x => by simpa using hε.le⟩
    ext x : 1
    rw [hK]
    simp [a, b, Kernel.deterministic_apply]
