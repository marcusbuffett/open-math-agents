import OMAStatements.S_mo_428329
import Mathlib

open Polynomial
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  classical
  intro h
  let f : ℂ[X] := X ^ 10 + X ^ 4 + X ^ 3 + X ^ 2 + X
  have hf : f.natDegree = 10 := by
    dsimp [f]
    compute_degree!
  obtain ⟨g, y, hm, hg, hs, he⟩ := h f hf
  have hi : IsIntegral ℂ[X] y := by
    refine ⟨g.map (C : ℂ →+* ℂ[X]) - C f, ?_, ?_⟩
    · apply (hm.map _).sub_of_left
      rw [degree_map_eq_of_injective C_injective]
      exact (degree_C_le.trans_lt (by rw [degree_eq_natDegree hm.ne_zero, hg]; norm_num))
    · simpa [map_sub, aeval_def, eval₂_map] using sub_eq_zero.mpr he
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hcomp : g.comp p = f := by
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    rw [show algebraMap ℂ[X] (RatFunc ℂ) p =
        IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ) p from rfl, aeval_algHom_apply] at he
    exact he
  have hp : p.natDegree = 1 := by
    have hd := congrArg natDegree hcomp
    rw [natDegree_comp, hg, hf] at hd
    omega
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp.le
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hp
  let t : ℂ := -b / a
  have ht : a * t + b = 0 := by
    dsimp [t]
    field_simp
    ring
  have hshift : f.comp (X + C t) = g.comp (C a * X) := by
    rw [← hcomp, comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← C_mul, add_assoc, ← C_add, ht, C_0, add_zero]
  have hsparse : ∀ k : ℕ, (f.comp (X + C t)).coeff k ≠ 0 → g.coeff k ≠ 0 := by
    intro k hne hz
    have hh := congrArg (fun p : ℂ[X] => p.coeff k) hshift
    exact hne (by simpa [comp_C_mul_X_coeff, hz] using hh)
  let support := (Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0)
  have enough (s : Finset ℕ) (hcard : s.card = 4)
      (hindices : ∀ k ∈ s, 1 ≤ k ∧ k ≤ 9 ∧ (f.comp (X + C t)).coeff k ≠ 0) : False := by
    have hsub : s ⊆ support := by
      intro k hk
      obtain ⟨hl, hu, hn⟩ := hindices k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hsparse k hn⟩
    have hc := Finset.card_le_card hsub
    change support.card ≤ 3 at hs
    omega
  by_cases h0 : t = 0
  · apply enough {1, 2, 3, 4} (by decide)
    intro k hk
    simp at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      norm_num [h0, f, coeff_add, coeff_X_pow, coeff_X]
  · apply enough {6, 7, 8, 9} (by decide)
    intro k hk
    simp at hk
    simp only [f, add_comp, pow_comp, X_comp, coeff_add, coeff_X_add_C_pow]
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [coeff_X, Nat.choose, h0]
