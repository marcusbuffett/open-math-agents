import OMAStatements.S_mo_219360
import Mathlib

open OMA.S_mo_219360

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have hJ : J = Module.annihilator R (S ⧸ A) := by
    ext r
    change (∀ t : S, algebraMap R S r * t ∈ A) ↔ r ∈ Module.annihilator R (S ⧸ A)
    rw [Module.mem_annihilator]
    constructor
    · intro hr q
      obtain ⟨t, rfl⟩ := A.mkQ_surjective q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simpa [Algebra.smul_def] using hr t
    · intro hr t
      have h := hr (A.mkQ t)
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      simpa [Algebra.smul_def] using h
  refine ⟨?_, hJ, ?_⟩
  · intro D
    constructor
    · intro h x hx
      have ht : ∀ t : S, x * t ∈ A := h hx
      simpa using ht 1
    · intro h x hx
      change ∀ t : S, x * t ∈ A
      intro t
      exact h _ (D.mul_mem_right t hx)
  · rw [hJ, Module.support_eq_zeroLocus]
