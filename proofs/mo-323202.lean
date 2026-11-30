import OMAStatements.S_mo_323202


open Matrix OMA.S_mo_323202
open scoped BigOperators

private def updated {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b c : ι → ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  fun i j => if i ∈ s then A i j + b i * c j else A i j

private theorem fixed_row_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b c : ι → ℝ) (k : ι) (s : Finset ι) :
    ((updated A b c s).updateRow k c).det = (A.updateRow k c).det := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : updated A b c ∅ = A := by
      ext x y
      simp [updated]
    rw [heq]
  | @insert i s hi ih =>
    by_cases hik : i = k
    · subst i
      convert ih using 2
      ext x y
      by_cases hx : x = k <;> simp [updated, Matrix.updateRow_apply, hx]
    · let M := (updated A b c s).updateRow k c
      have heq : (updated A b c (insert i s)).updateRow k c =
          M.updateRow i (M i + b i • M k) := by
        ext x y
        by_cases hxk : x = k
        · subst x
          simp [M, Matrix.updateRow_apply, Ne.symm hik]
        · by_cases hxi : x = i
          · subst x
            simp [M, updated, Matrix.updateRow_apply, hik, hi]
          · simp [M, updated, Matrix.updateRow_apply, hxk, hxi]
      rw [heq, Matrix.det_updateRow_add_smul_self _ hik, ih]

private theorem updated_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b c : ι → ℝ) (s : Finset ι) :
    (updated A b c s).det = A.det + ∑ i ∈ s, b i * (A.updateRow i c).det := by
  induction s using Finset.induction_on with
  | empty =>
    have heq : updated A b c ∅ = A := by
      ext x y
      simp [updated]
    rw [heq]
    simp
  | @insert i s hi ih =>
    let M := updated A b c s
    have heq : updated A b c (insert i s) = M.updateRow i (M i + b i • c) := by
      ext x y
      by_cases hx : x = i
      · subst x
        simp [M, updated, Matrix.updateRow_apply, hi]
      · simp [M, updated, Matrix.updateRow_apply, hx]
    rw [heq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, fixed_row_det, ih, Finset.sum_insert hi]
    ring

private theorem det_sub_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b c : ι → ℝ) :
    (A - vecMulVec b c).det = A.det - ∑ i, ∑ j, A.adjugate j i * (b i * c j) := by
  have heq : A - vecMulVec b c = updated A (-b) c Finset.univ := by
    ext i j
    simp [updated, sub_eq_add_neg, Matrix.vecMulVec_apply]
  rw [heq, updated_det, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hc : (A.updateRow i c).det = (Aᵀ.adjugate *ᵥ c) i := by
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply,
      Matrix.updateCol_transpose, Matrix.det_transpose]
  rw [hc, ← Matrix.adjugate_transpose, Matrix.mulVec, dotProduct]
  simp only [Pi.neg_apply, neg_mul, Matrix.transpose_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_323202.main := by
  classical
  intro ι hfin heq A _
  have h (b c : ι → ℝ) (s : Finset ι) :
      principal (A - vecMulVec b c) s =
        principal A s - vecMulVec (fun i : s => b i) (fun j : s => c j) := rfl
  constructor
  · rintro ⟨b, c, H⟩
    refine ⟨vecMulVec b c, ?_, ?_⟩
    · intro i j k l
      simp only [Matrix.vecMulVec_apply]
      ring
    · intro s
      have hs := H s
      rw [h, det_sub_rank_one] at hs
      simp only [Matrix.vecMulVec_apply]
      linarith
  · rintro ⟨X, hminor, hcoeff⟩
    have hfactor : ∃ b c : ι → ℝ, X = vecMulVec b c := by
      by_cases hzero : ∀ i j, X i j = 0
      · refine ⟨0, 0, ?_⟩
        ext i j
        simp [hzero, Matrix.vecMulVec_apply]
      · push Not at hzero
        obtain ⟨i, j, hpivot⟩ := hzero
        refine ⟨fun k => X k j, fun l => X i l / X i j, ?_⟩
        ext k l
        simp only [Matrix.vecMulVec_apply, ← mul_div_assoc]
        rw [eq_div_iff hpivot]
        exact hminor k l i j
    obtain ⟨b, c, rfl⟩ := hfactor
    refine ⟨b, c, fun s => ?_⟩
    have hs := hcoeff s
    simp only [Matrix.vecMulVec_apply] at hs
    rw [h, det_sub_rank_one]
    linarith
