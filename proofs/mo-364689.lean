import OMAStatements.S_mo_364689
import Mathlib

open OMA.S_mo_364689
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ x y
  have conjugate (c : G) (hc : Commute c x) :
      Commute (c * y⁻¹) (x * y) ↔ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
    constructor
    · intro h
      calc
        _ = x⁻¹ * ((c * y⁻¹) * (x * y)) * y * c⁻¹ := by
          simp only [← mul_assoc]
          rw [← hc.inv_right.eq]
          rw [pow_two]
          group
        _ = y := by rw [h.eq]; group
    · intro h
      show (c * y⁻¹) * (x * y) = (x * y) * (c * y⁻¹)
      calc
        _ = x * (c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹) * c * y⁻¹ := by
          simp only [← mul_assoc]
          rw [← hc.eq]
          group
        _ = _ := by rw [h]; group
  by_cases h : ∃ c : G, Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y
  · rw [if_pos h]
    obtain ⟨w, hwx, hw⟩ := h
    have hwy := (conjugate w hwx).2 hw
    symm
    apply Finset.card_bijective (Equiv.mulRight w) (Equiv.mulRight w).bijective
    intro c
    simp only [common, cosetCut, Finset.mem_filter, Finset.mem_univ, true_and]
    change (Commute c x ∧ Commute c y) ↔
      (Commute (c * w) x ∧ Commute (c * w * y⁻¹) (x * y))
    constructor
    · rintro ⟨hcx, hcy⟩
      exact ⟨hcx.mul_left hwx, by
        simpa only [mul_assoc] using (hcx.mul_right hcy).mul_left hwy⟩
    · rintro ⟨hcx, hcxy⟩
      have hc₁ : Commute c x := by
        simpa using hcx.mul_left hwx.inv_left
      have hc₂ : Commute c (x * y) := by
        have hcxy' : Commute (c * (w * y⁻¹)) (x * y) := by
          simpa only [mul_assoc] using hcxy
        have hcancel : c * (w * y⁻¹) * (w * y⁻¹)⁻¹ = c := by group
        simpa only [hcancel] using hcxy'.mul_left hwy.inv_left
      exact ⟨hc₁, by simpa [← mul_assoc] using hc₁.inv_right.mul_right hc₂⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hc' : Commute c x ∧ Commute (c * y⁻¹) (x * y) := by
      simpa [cosetCut] using hc
    exact h ⟨c, hc'.1, (conjugate c hc'.1).1 hc'.2⟩
