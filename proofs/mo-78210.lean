import OMAStatements.S_mo_78210
import Mathlib

open OMA.S_mo_78210 ValuativeRel
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_78210.main := by
  classical
  intro K _ _ _ _ χ hχ
  have square_value (u : (𝒪[K])ˣ) : value (χ ^ 2) u = (value χ u) ^ 2 := by
    simp [value, pow_two, MonoidHom.mul_apply]
  have hsq : ∃ n, ∀ u, AtLevel n u → value (χ ^ 2) u = 1 :=
    ⟨Nat.find hχ, fun u hu => by rw [square_value, Nat.find_spec hχ u hu, one_pow]⟩
  have level (n : ℕ) :
      Nat.find hsq ≤ n ↔ ∀ u, AtLevel n u → value χ u = 1 ∨ value χ u = -1 := by
    simp_rw [← sq_eq_one_iff, ← square_value]
    exact ⟨fun hn u hu => Nat.find_spec hsq u (Ideal.pow_le_pow_right hn hu), Nat.find_min' hsq⟩
  refine ⟨hsq, (level _).2 (fun u hu => Or.inl (Nat.find_spec hχ u hu)), level, ?_⟩
  rw [← level]
  omega
