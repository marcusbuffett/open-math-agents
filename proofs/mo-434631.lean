import OMAStatements.S_mo_434631

open OMA.S_mo_434631
open scoped BigOperators

open Polynomial Topology
open scoped Classical

private theorem squareCoords_continuous (n : ℕ) : Continuous (squareCoords n) := by
  apply continuous_pi
  intro k
  simp only [squareCoords, pow_two, ofFn_eq_sum_monomial, Finset.sum_mul, Finset.mul_sum,
    finsetSum_coeff, monomial_mul_monomial, coeff_monomial]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split_ifs
  · exact (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) j).mul (continuous_apply i)
  · exact continuous_const

private theorem squareCoords_fibres (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    squareCoords n u = squareCoords n v ↔ u = v ∨ u = -v := by
  let p := ofFn (n + 1) u
  let q := ofFn (n + 1) v
  constructor
  · intro h
    have degree_bound (w : Fin (n + 1) → ℝ) : ((ofFn (n + 1) w) ^ 2).natDegree ≤ 2 * n := by
      have hw := ofFn_natDegree_lt (n := n + 1) (R := ℝ) (by omega) w
      rw [pow_two]
      exact natDegree_mul_le.trans (by omega)
    have hpq : p ^ 2 = q ^ 2 := by
      ext k
      by_cases hk : k < 2 * n + 1
      · exact congrFun h ⟨k, hk⟩
      · rw [coeff_eq_zero_of_natDegree_lt ((degree_bound u).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((degree_bound v).trans_lt (by omega))]
    have hprod : (p - q) * (p + q) = 0 := by
      linear_combination hpq
    rcases mul_eq_zero.mp hprod with hd | hs
    · exact Or.inl (injective_ofFn (n + 1) (sub_eq_zero.mp hd))
    · have hn : p = -q := eq_neg_of_add_eq_zero_left hs
      exact Or.inr (injective_ofFn (n + 1) (by simpa [p, q] using hn))
  · rintro (rfl | rfl)
    · rfl
    · ext k
      simp [squareCoords]

theorem OMA.solution : type_of% @OMA.S_mo_434631.main := by
  intro n _
  refine ⟨squareCoords_continuous n, squareCoords_fibres n, ?_⟩
  let e : Quotient (antipodal n) → (Fin (2 * n + 1) → ℝ) :=
    Quotient.lift (fun u : UnitSphere n => squareCoords n u.val)
      (fun u v h => (squareCoords_fibres n u.val v.val).mpr h)
  have he : Function.Injective e := by
    intro u v
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    intro h
    exact Quotient.sound ((squareCoords_fibres n _ _).mp h)
  have hc : Continuous e := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (squareCoords_continuous n).comp continuous_subtype_val
  let : CompactSpace (UnitSphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ⟨e, (hc.isClosedEmbedding he).isEmbedding, fun _ => rfl⟩
