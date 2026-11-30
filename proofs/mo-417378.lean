import OMAStatements.S_mo_417378

open OMA.S_mo_417378
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_417378.main := by
  classical
  intro V E F _ _ _ ends corners edges hend hinc color
  have count (w : E → ℕ) : (∑ f : F, ∑ i : Fin 3, w (edges f i)) = 2 * ∑ e : E, w e := by
    calc
      (∑ f : F, ∑ i : Fin 3, w (edges f i)) = ∑ p : F × Fin 3, w (edges p.1 p.2) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ p : F × Fin 3, ∑ e : E, if edges p.1 p.2 = e then w e else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        symm
        rw [Finset.sum_eq_single (edges p.1 p.2)]
        · simp
        · intro _ _ h
          exact if_neg (Ne.symm h)
        · simp
      _ = ∑ e : E, ∑ p : F × Fin 3, if edges p.1 p.2 = e then w e else 0 :=
        Finset.sum_comm
      _ = ∑ e : E, 2 * w e := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hinc e]
        rfl
      _ = 2 * ∑ e : E, w e := (Finset.mul_sum ..).symm
  have total : 3 * Fintype.card F = 2 * Fintype.card E := by
    simpa [mul_comm] using count (fun _ => 1)
  have face (f : F) : (∑ i : Fin 3, crosses color (ends (edges f i))) ≤ 2 := by
    simp only [hend, Fin.sum_univ_three, crosses, Sym2.lift_mk]
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    rw [h01, h12, h20]
    cases color (corners f 0) <;> cases color (corners f 1) <;>
      cases color (corners f 2) <;> decide
  have bound : 2 * (∑ e : E, crosses color (ends e)) ≤ 2 * Fintype.card F := by
    rw [← count]
    simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset F)) (fun f _ => face f)
  omega
