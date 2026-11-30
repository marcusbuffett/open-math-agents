import OMAStatements.S_mo_235777

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_monomial, map_mul, map_natCast, Finset.sum_mul]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hj := Finset.mem_range.mpr (Nat.mod_lt j hm)
  rw [Finset.sum_eq_single_of_mem (j % m) hj]
  · rw [if_pos rfl]
    congr 1
    conv_lhs => rw [← Nat.mod_add_div j m]
    rw [pow_add, pow_mul, hz, one_pow, mul_one]
  · intro r _ hr
    simp [Ne.symm hr]
