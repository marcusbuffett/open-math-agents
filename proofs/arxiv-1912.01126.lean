import OMAStatements.S_arxiv_1912_01126

open PowerSeries Finset OMA.S_arxiv_1912_01126
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126.main := by
  classical
  intro K _ a b c u hu heq
  let t : PowerSeries K := X * reciprocalOneSubX K
  have ht0 : constantCoeff t = 0 := by simp [t]
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  let v := u.subst t
  refine ⟨v, ?_, ?_, ?_⟩
  · change MvPowerSeries.constantCoeff (u.subst t) = 0
    rw [constantCoeff_subst ht]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff, hu]
    | succ j =>
      have hz : MvPowerSeries.constantCoeff t = 0 := ht0
      simp [pow_succ, hz]
  · intro n
    have hpow (j : ℕ) : reciprocalOneSubX K ^ j = (invOneSubPow K j).val := by
      simp [reciprocalOneSubX, invOneSubPow_eq_inv_one_sub_pow]
    have hcoeff (j : ℕ) :
        coeff (n + 1) (t ^ j) = if j ≤ n + 1 then
          coeff (n + 1 - j) ((invOneSubPow K j).val) else 0 := by
      rw [show t ^ j = X ^ j * (invOneSubPow K j).val from by
        dsimp [t]; rw [mul_pow, hpow]]
      exact coeff_X_pow_mul' _ _ _
    change coeff (n + 1) (u.subst t) = _
    rw [coeff_subst' ht]
    let term (j : ℕ) := coeff j u • coeff (n + 1) (t ^ j)
    let succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
    have hs : Function.support term ⊆ ↑((range (n + 1)).map succEmb) := by
      intro j hj
      apply mem_coe.mpr
      by_cases hj0 : j = 0
      · subst j
        exact (hj (by simp [term, coeff_zero_eq_constantCoeff, hu])).elim
      by_cases hjn : j ≤ n + 1
      · exact mem_map.mpr ⟨j - 1, mem_range.mpr (by omega), by
          change j - 1 + 1 = j
          omega⟩
      · exact (hj (by simp [term, hcoeff, hjn])).elim
    change (∑ᶠ j, term j) = _
    rw [finsum_eq_sum_of_support_subset _ hs, sum_map]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    change (coeff (k + 1) u) • coeff (n + 1) (t ^ (k + 1)) = _
    rw [hcoeff, if_pos (by omega), invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
    have : k + (n + 1 - (k + 1)) = n := by omega
    rw [this, smul_eq_mul, mul_comm]
  · have h := congrArg (substAlgHom (R := K) ht) heq
    simp only [map_add, map_mul, map_one, map_pow, coe_substAlgHom, subst_X ht, subst_C] at h
    simpa only [C, v, t] using h
