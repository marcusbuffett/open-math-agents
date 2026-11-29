import OMAStatements.S_arxiv_2603_08378

open scoped BigOperators ENNReal

open OMA.S_arxiv_2603_08378

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08378.main := by
  intro n σ _ K
  let a : ℝ := ↑(n + 1 : ℕ)
  let x := periodOne (n + 1)
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_pos n
  have hs : (Real.sqrt (a ^ 2 + 4)) ^ 2 = a ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsa : a < Real.sqrt (a ^ 2 + 4) := by
    nlinarith [Real.sqrt_nonneg (a ^ 2 + 4), sq_nonneg a]
  have hx : 0 < x := by
    change 0 < (Real.sqrt (a ^ 2 + 4) - a) / 2
    linarith
  have hquad : x * (a + x) = 1 := by
    change ((Real.sqrt (a ^ 2 + 4) - a) / 2) *
      (a + (Real.sqrt (a ^ 2 + 4) - a) / 2) = 1
    nlinarith only [hs]
  have hx₁ : x < 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr ha)]
  have hgauss : gauss x = x := by
    have he : 1 / x = a + x := (div_eq_iff hx.ne').mpr (by simpa [mul_comm] using hquad.symm)
    rw [gauss, he, add_comm]
    exact (Int.fract_add_natCast x (n + 1)).trans
      (Int.fract_eq_self.mpr ⟨hx.le, hx₁⟩)
  have hi (j : ℕ) : gauss^[j] x = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, hgauss, ih]
  have hw (j : ℕ) : orbitWeight x j = x ^ j := by simp [orbitWeight, hi]
  let c := x ^ (-(1 / σ))
  have ht (j : ℕ) : term σ x j = x ^ j * c := by rw [term, hw, hi]
  have hc : 0 ≤ c := Real.rpow_nonneg hx.le _
  have hsum : (∑' j : ℕ, x ^ j * c) = (1 - x)⁻¹ * c := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hx.le hx₁]
  have hpow : x ^ (K + 1) < 1 := pow_lt_one₀ hx.le hx₁ (by omega)
  change brjuno σ x = ENNReal.ofReal
    ((∑ j ∈ Finset.range (K + 1), term σ x j) / (1 - orbitWeight x (K + 1)))
  simp only [brjuno, ht, hw]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one hx.le hx₁).mul_right c), hsum, ← Finset.sum_mul]
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr hpow.ne')).mpr
  have hg := geom_sum_mul_neg x (K + 1)
  calc
    (1 - x)⁻¹ * c * (1 - x ^ (K + 1)) =
        ((1 - x)⁻¹ * (1 - x)) * (∑ j ∈ Finset.range (K + 1), x ^ j) * c := by rw [← hg]; ring
    _ = _ := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hx₁.ne'), one_mul]
