import OMAStatements.S_mo_88799

open OMA.S_mo_88799
open scoped BigOperators

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_88799.main := by
  intro P hP b f g
  have hb (h : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x : ℝ × ℝ) :
      h x = ∑ i : Fin 3, b.coord i x * h (b i) := by
    conv_lhs => rw [← b.affineCombination_coord_eq_self x]
    rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x)]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
    simp [smul_eq_mul]
  have hcont (i : Fin 3) : Continuous (b.coord i) :=
    (b.coord i).continuous_of_finiteDimensional
  have ht (i j : Fin 3) :
      IntegrableOn (fun x ↦ (f (b i) * g (b j)) * (b.coord i x * b.coord j x)) P :=
    (continuous_const.mul ((hcont i).mul (hcont j))).continuousOn.integrableOn_compact hP
  calc
    (∫ x in P, f x * g x) =
        ∫ x in P, ∑ i : Fin 3, ∑ j : Fin 3,
          (f (b i) * g (b j)) * (b.coord i x * b.coord j x) := by
      congr 1
      funext x
      rw [hb f, hb g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul]
        · exact fun j _ ↦ ht i j
      · intro i _
        exact integrable_finsetSum _ (fun j _ ↦ ht i j)
