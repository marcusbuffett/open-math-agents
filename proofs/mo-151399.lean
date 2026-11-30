import OMAStatements.S_mo_151399

open MvPolynomial OMA.S_mo_151399

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  intro n r
  classical
  rw [Finset.prod_add, coeff_sum]
  simp only [Finset.prod_const_one, mul_one, ← monomial_sum_one, coeff_monomial]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro H _
  congr 1
  apply propext
  constructor
  · intro h
    ext v
    simp [incidence, h]
  · intro h v
    have hv := congrArg (fun s : Fin n →₀ ℕ => s v) h
    simpa [incidence] using hv
