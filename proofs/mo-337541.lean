import OMAStatements.S_mo_337541
import Mathlib

open OMA.S_mo_337541

open MeasureTheory Set

private theorem preimage_target_zero :
    target ⁻¹' ({0} : Set ℝ) = Iio (1 / 2) := by
  ext x
  simp [target]

private theorem preimage_target_one :
    target ⁻¹' ({1} : Set ℝ) = Ici (1 / 2) := by
  ext x
  simp [target, not_lt]

private theorem atom_zero (ht : Measurable target) :
    inputLaw.map target {0} = ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply ht (measurableSet_singleton _), preimage_target_zero,
    inputLaw, Measure.restrict_apply measurableSet_Iio]
  rw [show Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h, h0, _⟩
      exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      exact ⟨h, h0, by linarith⟩]
  simp [Real.volume_Ico]

private theorem atom_one (ht : Measurable target) :
    inputLaw.map target {1} = ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply ht (measurableSet_singleton _), preimage_target_one,
    inputLaw, Measure.restrict_apply measurableSet_Ici]
  rw [show Ici (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (1 / 2) 1 by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h, _, h1⟩
      exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩
      exact ⟨h, by linarith, h1⟩]
  rw [Real.volume_Icc]
  congr 1
  ring

private theorem no_atom (p : Polynomial ℝ) (a : ℝ) (hp : p ≠ Polynomial.C a) :
    inputLaw.map (fun x => p.eval x) {a} = 0 := by
  rw [Measure.map_apply p.continuous.measurable (measurableSet_singleton _)]
  have h := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hp)
  apply measure_mono_null (t := {x | (p - Polynomial.C a).IsRoot x})
  · intro x hx
    simpa [Polynomial.IsRoot, sub_eq_zero] using hx
  · rw [inputLaw, Measure.restrict_apply h.measurableSet]
    exact measure_mono_null inter_subset_left (h.measure_zero volume)

theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  have ht : Measurable target :=
    measurable_const.ite measurableSet_Iio measurable_const
  refine ⟨ht, ⟨by simp [inputLaw, Real.volume_Icc]⟩, fun p => ?_⟩
  by_cases hp : p = 0
  · refine ⟨{1}, measurableSet_singleton _, ?_⟩
    rw [atom_one ht, no_atom p 1 (by simp [hp])]
    norm_num
  · refine ⟨{0}, measurableSet_singleton _, ?_⟩
    rw [atom_zero ht, no_atom p 0 (by simpa using hp)]
    norm_num
