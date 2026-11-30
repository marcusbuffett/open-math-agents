import OMAStatements.S_mo_457964

open OMA.S_mo_457964
open scoped BigOperators

open MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  classical
  intro k G ι _ _ _ _ p _ _ _ e hc hi _ ho hs
  have hleft (f : MonoidAlgebra k G) : (∑ i, f * e i) = f := by
    rw [← Finset.mul_sum, hs, mul_one]
  have hright (v : ∀ i, block (e i)) (j : ι) : (∑ i, (v i).val) * e j = (v j).val := by
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · exact (v j).property
    · intro i _ hij
      rw [← (v i).property, mul_assoc, ho i j hij, mul_zero]
    · simp
  let F : MonoidAlgebra k G ≃ (∀ i, block (e i)) :=
    { toFun := fun f i => ⟨f * e i, by rw [mul_assoc, hi]⟩
      invFun := fun v => ∑ i, (v i).val
      left_inv := hleft
      right_inv := fun v => funext fun j => Subtype.ext (hright v j) }
  refine ⟨F, ?_, fun _ => rfl, ?_⟩
  · intro f i
    change f * e i = _
    unfold fourierCoordinate
    rw [Finsupp.sum, ← Finset.sum_mul]
    congr 1
    exact (sum_coeff_single f).symm
  · intro f g i
    change (f * g) * e i = (f * e i) * (g * e i)
    rw [mul_assoc f, mul_assoc f, hc i, mul_assoc g, hi]
