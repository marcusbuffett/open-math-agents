import OMAStatements.S_mo_100261
import Mathlib

open Set MeasureTheory OMA.S_mo_100261
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hBc hBv hB hv hv'
  let t := v ^ (1 / (Module.finrank ℝ E : ℝ))
  change IsProbabilityMeasure (μ.restrict B) ∧ _ ∧
    (∀ p ∈ B, (μ.restrict B) {c | p ∈ sample B t c} =
      μ (B ∩ (fun x ↦ (1 - t)⁻¹ • (p - t • x)) '' B))
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have ht : 0 < t := Real.rpow_pos_of_pos hv _
  have ht' : t < 1 := Real.rpow_lt_one hv.le hv' (by positivity)
  have htV : t ^ Module.finrank ℝ E = v := by
    change (v ^ (1 / (Module.finrank ℝ E : ℝ))) ^ Module.finrank ℝ E = v
    rw [← Real.rpow_mul_natCast hv.le, one_div_mul_cancel hn.ne', Real.rpow_one]
  have ht₁ : 1 - t ≠ 0 := by linarith
  refine ⟨⟨by simpa using hB⟩, ?_, ?_⟩
  · intro c hc
    refine ⟨(hBc.smul t).vadd _, (hBv.smul t).vadd _, ?_, ?_⟩
    · rintro p ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact hBv hc hx (by linarith : 0 ≤ 1 - t) ht.le (by ring)
    · rw [sample, measure_vadd, Measure.addHaar_smul_of_nonneg _ ht.le, hB, mul_one, htV]
  · intro p _
    have hevent : {c | p ∈ sample B t c} = (fun x ↦ (1 - t)⁻¹ • (p - t • x)) '' B := by
      ext c
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
        change (1 - t) • c + t • x = p at h
        refine ⟨x, hx, ?_⟩
        change (1 - t)⁻¹ • (p - t • x) = c
        rw [← h, add_sub_cancel_right, inv_smul_smul₀ ht₁]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨t • x, ⟨x, hx, rfl⟩, ?_⟩
        change (1 - t) • ((1 - t)⁻¹ • (p - t • x)) + t • x = p
        rw [smul_inv_smul₀ ht₁, sub_add_cancel]
    rw [hevent, Measure.restrict_apply (hBc.image (by fun_prop)).isClosed.measurableSet, inter_comm]
