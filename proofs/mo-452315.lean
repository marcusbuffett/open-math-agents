import OMAStatements.S_mo_452315

open OMA.S_mo_452315 Matrix

private abbrev mat (A : points) : Matrix (Fin 5) (Fin 5) ℤ :=
  A.val.val

private theorem form_sum (A : points) (i j : Fin 5) :
    ∑ k : Fin 5, (mat A k i * ((k.val : ℤ) + 1)) * mat A k j = form i j := by
  have h : (mat A)ᵀ * form * mat A = form := A.property
  have he := congrFun (congrFun h i) j
  rw [Matrix.mul_apply] at he
  simpa only [form, Matrix.mul_diagonal, Matrix.transpose_apply] using he

private theorem diagonal_columns (A : points) (i : Fin 5) :
    (∀ k : Fin 5, k ≠ i → mat A k i = 0) ∧ (mat A i i) ^ 2 = 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hz (k : Fin 5) (hki : k < i) : mat A k i = 0 := by
      obtain ⟨hk, hsq⟩ := ih k hki
      have h := form_sum A k i
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hk j hj]) (by simp)] at h
      rw [form, Matrix.diagonal_apply_ne _ hki.ne] at h
      have hn : mat A k k ≠ 0 := by intro hh; simp [hh] at hsq
      have hw : (k.val : ℤ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hn hw)
    have hnorm := form_sum A i i
    rw [form, Matrix.diagonal_apply_eq] at hnorm
    have hnonneg (k : Fin 5) : 0 ≤ mat A k i * ((k.val : ℤ) + 1) * mat A k i := by
      rw [mul_right_comm, ← sq]
      positivity
    have hzero (k : Fin 5) (hik : i < k) : mat A k i = 0 := by
      by_contra hne
      have hsq : 1 ≤ mat A k i ^ 2 := by
        have hsq' := sq_nonneg (mat A k i)
        have hsq_ne := pow_ne_zero 2 hne
        omega
      have hle := Finset.single_le_sum (f := fun l : Fin 5 =>
        mat A l i * ((l.val : ℤ) + 1) * mat A l i)
        (fun l _ => hnonneg l) (Finset.mem_univ k)
      rw [hnorm, mul_right_comm, ← sq] at hle
      have hweight : (i.val : ℤ) < (k.val : ℤ) := by exact_mod_cast hik
      nlinarith
    have hoff (k : Fin 5) (hki : k ≠ i) : mat A k i = 0 :=
      hki.lt_or_gt.elim (hz k) (hzero k)
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hoff j hj]) (by simp),
      mul_right_comm, ← sq] at hnorm
    have hnonzero : (i.val : ℤ) + 1 ≠ 0 := by positivity
    exact ⟨hoff, mul_right_cancel₀ hnonzero (by simpa only [one_mul] using hnorm)⟩

private theorem matrix_diag (A : points) : mat A = Matrix.diagonal (fun i => mat A i i) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ h, (diagonal_columns A j).1 i h]

private theorem commute_all (A B : points) : A * B = B * A := by
  apply Subtype.ext
  apply Subtype.ext
  change mat A * mat B = mat B * mat A
  rw [matrix_diag A, matrix_diag B, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private theorem square_eq_one (A : points) : A * A = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change mat A * mat A = 1
  rw [matrix_diag A, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simpa only [pow_two] using (diagonal_columns A i).2

private def signs (k i : Fin 5) : ℤ :=
  if k ≠ 0 ∧ (i = 0 ∨ i = k) then -1 else 1

private def examplePoint (k : Fin 5) : points :=
  ⟨⟨Matrix.diagonal (signs k), by
    rw [Matrix.det_diagonal]
    fin_cases k <;> simp [signs, Fin.prod_univ_succ]⟩, by
      change (Matrix.diagonal (signs k))ᵀ * form * Matrix.diagonal (signs k) = form
      rw [diagonal_transpose, form, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      unfold signs
      split <;> ring⟩

private theorem examplePoint_injective : Function.Injective examplePoint := by
  intro i j h
  by_contra hne
  have hval (k : Fin 5) := congrArg (fun A : points => mat A k k) h
  by_cases hi : i = 0
  · subst i
    simpa [examplePoint, mat, signs, Ne.symm hne] using hval j
  · simpa [examplePoint, mat, signs, hi, hne] using hval i

theorem OMA.solution : type_of% @OMA.S_mo_452315.main := by
  classical
  rintro ⟨A, B, htop⟩
  let S : Finset points := {1, A, B, A * B}
  have hm (x : points) : x ∈ S := by
    have hclosed (u v : points) (hu : u ∈ S) (hv : v ∈ S) : u * v ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      have hBA : B * A = A * B := commute_all B A
      have hBAB : B * (A * B) = A := by rw [← hBA, ← mul_assoc, square_eq_one, one_mul]
      have hAAB : A * (A * B) = B := by rw [← mul_assoc, square_eq_one, one_mul]
      have hABB : A * B * B = A := by rw [mul_assoc, square_eq_one, mul_one]
      have hABAB : A * B * (A * B) = 1 := square_eq_one _
      rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
        simp only [hu, hv, one_mul, mul_one, square_eq_one, hBA, hBAB, hAAB, hABB,
          hABAB, mul_assoc, true_or, or_true]
    let T : Subgroup points :=
      { carrier := S
        one_mem' := by simp [S]
        mul_mem' := hclosed _ _
        inv_mem' := fun {y} hy => by
          have h : y⁻¹ = y := by
            apply mul_left_cancel (a := y)
            rw [mul_inv_cancel, square_eq_one]
          rwa [h] }
    have hle : Subgroup.closure ({A, B} : Set points) ≤ T := by
      apply (Subgroup.closure_le (K := T)).mpr
      intro y hy
      change y ∈ S
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [S]
    rw [htop] at hle
    exact hle (Subgroup.mem_top x)
  let inject : Fin 5 → S := fun k => ⟨examplePoint k, hm _⟩
  have hlo := Fintype.card_le_of_injective inject
    (fun _ _ h => examplePoint_injective (congrArg Subtype.val h))
  rw [Fintype.card_fin, Fintype.card_coe] at hlo
  have hhi : S.card ≤ 4 := by
    unfold S
    calc
      _ ≤ ({A, B, A * B} : Finset points).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({B, A * B} : Finset points).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ (({A * B} : Finset points).card + 1) + 1 + 1 := by
        have h := Finset.card_insert_le B ({A * B} : Finset points)
        omega
      _ = 4 := by simp
  omega
