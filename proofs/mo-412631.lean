import OMAStatements.S_mo_412631
import Mathlib

private theorem spectrum_empty_iff {K E : Type} [Field K] [Field E] [Algebra K E] (a : E) :
    spectrum K a = ∅ ↔ a ∉ Set.range (algebraMap K E) := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [spectrum.notMem_iff, isUnit_iff_ne_zero, sub_ne_zero, Set.mem_range, not_exists]

theorem OMA.solution : type_of% @OMA.S_mo_412631.main := by
  refine ⟨fun K E _ _ _ a ↦ spectrum_empty_iff a, ?_⟩
  intro p hp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p])) (show 0 < (2 : ℕ) by decide)
  refine ⟨a, ha, (spectrum_empty_iff a).2 ?_⟩
  rintro ⟨x, hx⟩
  have he : x ^ 2 = (p : ℚ_[p]) := by
    apply (algebraMap ℚ_[p] ℂ_[p]).injective
    rw [map_pow, hx, ha]
  have hx0 : x ≠ 0 := by
    intro h
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact hp0 (by simpa [h] using he.symm)
  rw [pow_two] at he
  have hv := Padic.valuation_mul hx0 hx0
  rw [he, Padic.valuation_p] at hv
  omega
