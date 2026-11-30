import OMAStatements.S_mo_58586


open Matrix OMA.S_mo_58586
open scoped BigOperators

private theorem residual_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ)
    (hM : ∀ i j, j ∉ neighbors i → M i j = 0)
    (S : Finset (Fin n)) (hz : ∀ j ∉ S, z j = 0) (i : Fin n) :
    rowResidual M q S (fun j => z j) i = (M *ᵥ z) i + q i := by
  unfold rowResidual
  rw [Matrix.mulVec, dotProduct, add_comm (q i)]
  congr 1
  rw [Finset.sum_coe_sort S (fun j => if j ∈ neighbors i then M i j * z j else 0)]
  calc
    _ = ∑ j ∈ S, M i j * z j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ neighbors i <;> simp [hj, hM _ _]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [hz _ hj]

theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  classical
  intro n M q hM
  constructor
  · rintro ⟨z, hz, hr, hc⟩
    let S := Finset.univ.filter fun i => z i ≠ 0
    have hoff : ∀ j ∉ S, z j = 0 := by
      intro j hj
      simpa [S] using hj
    have hzprod : ∀ i, z i * ((M *ᵥ z) i + q i) = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hz j) (hr j))).mp
        hc i (Finset.mem_univ _)
    refine ⟨S, fun j => z j, fun j => hz j, ?_, ?_⟩
    · intro i hi
      rw [residual_eq M q z hM S hoff]
      exact (mul_eq_zero.mp (hzprod i)).resolve_left (by simpa [S] using hi)
    · intro i _
      rw [residual_eq M q z hM S hoff]
      exact hr i
  · rintro ⟨S, x, hx, hactive, hinactive⟩
    let z : Fin n → ℝ := fun i => if h : i ∈ S then x ⟨i, h⟩ else 0
    have hoff : ∀ i ∉ S, z i = 0 := fun i hi => dif_neg hi
    have hr : ∀ i, rowResidual M q S x i = (M *ᵥ z) i + q i := by
      intro i
      convert residual_eq M q z hM S hoff i using 2
      funext j
      simp [z, j.property]
    refine ⟨z, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simpa [z, hi] using hx ⟨i, hi⟩
      · simp [z, hi]
    · intro i
      rw [← hr]
      by_cases hi : i ∈ S
      · simp [hactive i hi]
      · exact hinactive i hi
    · unfold dotProduct
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · change z i * ((M *ᵥ z) i + q i) = 0
        rw [← hr, hactive i hi, mul_zero]
      · rw [hoff i hi, zero_mul]
