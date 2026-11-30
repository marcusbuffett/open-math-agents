import OMAStatements.S_mo_435102
import Mathlib

open Polynomial OMA.S_mo_435102

private theorem xCubed : x ^ 3 = 0 := by
  change AdjoinRoot.mk ((X : ℚ[X]) ^ 3) X ^ 3 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

private theorem xSquared : x ^ 2 ≠ 0 := by
  change AdjoinRoot.mk ((X : ℚ[X]) ^ 3) X ^ 2 ≠ 0
  rw [← map_pow, ne_eq, AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff]
  intro h
  simpa using h 2 (by decide)

private theorem substitutionRoot (c : ℚ) :
    (((X : ℚ[X]) ^ 3)).eval₂ (Algebra.ofId ℚ Jet).toRingHom
      (x + algebraMap ℚ Jet c * x ^ 2) = 0 := by
  rw [eval₂_pow, eval₂_X]
  linear_combination
    (1 + 3 * algebraMap ℚ Jet c * x +
      3 * (algebraMap ℚ Jet c) ^ 2 * x ^ 2 +
      (algebraMap ℚ Jet c) ^ 3 * x ^ 3) * xCubed

private noncomputable def substitute (c : ℚ) : Jet →ₐ[ℚ] Jet :=
  AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ Jet)
    (x + algebraMap ℚ Jet c * x ^ 2) (substitutionRoot c)

private theorem substitute_x (c : ℚ) : substitute c x = x + algebraMap ℚ Jet c * x ^ 2 :=
  AdjoinRoot.lift_root (substitutionRoot c)

private theorem substitute_comp (c d : ℚ) :
    (substitute c).comp (substitute d) = substitute (c + d) := by
  apply AdjoinRoot.algHom_ext
  change substitute c (substitute d x) = substitute (c + d) x
  rw [substitute_x d, map_add, map_mul, map_pow, AlgHom.commutes, substitute_x c,
    substitute_x (c + d), map_add]
  linear_combination
    (2 * algebraMap ℚ Jet d * algebraMap ℚ Jet c +
      algebraMap ℚ Jet d * (algebraMap ℚ Jet c)^2 * x) * xCubed

private theorem substitute_zero : substitute 0 = AlgHom.id ℚ Jet := by
  apply AdjoinRoot.algHom_ext
  change substitute 0 x = x
  simp [substitute_x]

theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  let σ : Jet ≃ₐ[ℚ] Jet := AlgEquiv.ofAlgHom (substitute 1) (substitute (-1))
    (by rw [substitute_comp, show (1 : ℚ) + -1 = 0 by norm_num, substitute_zero])
    (by rw [substitute_comp, show (-1 : ℚ) + 1 = 0 by norm_num, substitute_zero])
  have hs : σ x = x + x ^ 2 := by
    change substitute 1 x = _
    simp [substitute_x]
  have hmul : ∀ z : Jet, x ^ 2 * σ z = x ^ 2 * z := by
    intro z
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      change x ^ 2 * (σ (algebraMap ℚ Jet c) * σ x ^ n) =
        x ^ 2 * (algebraMap ℚ Jet c * x ^ n)
      rw [σ.commutes, hs, ← mul_assoc]
      cases n with
      | zero => simp
      | succ n =>
        have hleft : x ^ 2 * (x + x ^ 2) = 0 := by linear_combination (1 + x) * xCubed
        have hright : x ^ 2 * x = 0 := by linear_combination xCubed
        simp only [pow_succ]
        calc
          x ^ 2 * algebraMap ℚ Jet c * ((x + x ^ 2) ^ n * (x + x ^ 2)) =
              (x ^ 2 * (x + x ^ 2)) * (algebraMap ℚ Jet c * (x + x ^ 2) ^ n) := by ring
          _ = (x ^ 2 * x) * (algebraMap ℚ Jet c * x ^ n) := by rw [hleft, hright]; simp
          _ = _ := by ring
  refine ⟨σ, hs, hmul, ?_⟩
  intro y hy hyEq
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz⟩ := hy
  have hy' : y = x + x ^ 2 * z := by linear_combination hz
  have hsq : σ (x ^ 2) = x ^ 2 := by
    rw [map_pow, hs]
    linear_combination (2 + x) * xCubed
  rw [hy', map_add, map_mul, hs, hsq, hmul] at hyEq
  exact xSquared (by linear_combination hyEq)
