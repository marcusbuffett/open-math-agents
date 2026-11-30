import OMAStatements.S_mo_385948

open scoped BigOperators
open OMA.S_mo_385948

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  classical
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have he : A * Matrix.diagonal (fun j => if j ∈ s then 1 else 0) +
        B * Matrix.diagonal (fun j => if j ∈ s then 0 else 1) = mixedColumns A B s := by
      ext i j
      by_cases hj : j ∈ s <;> simp [mixedColumns, hj, Matrix.mul_diagonal]
    rw [← he]
    exact h _ _
  · intro h l m
    simp only [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal, Fintype.prod_add]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    let weight := (∏ j ∈ s, l j) * ∏ j ∈ sᶜ, m j
    have term (σ : Equiv.Perm (Fin n)) :
        ((∏ j ∈ s, A (σ j) j * l j) * ∏ j ∈ sᶜ, B (σ j) j * m j) =
          weight * ∏ j, mixedColumns A B s (σ j) j := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← Finset.prod_mul_prod_compl s (fun j => mixedColumns A B s (σ j) j)]
      simp only [mixedColumns]
      rw [Finset.prod_congr rfl (fun j hj => if_pos hj),
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_compl.mp hj))]
      dsimp [weight]
      ac_rfl
    simp_rw [term]
    rw [← Finset.mul_sum]
    change weight * (mixedColumns A B s).permanent = 0
    rw [h s, mul_zero]
