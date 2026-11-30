import OMAStatements.S_mo_418225

open OMA.S_mo_418225 Matrix

private theorem compactRotations :
    IsCompact (specialOrthogonalGroup (Fin 3) ℝ : Set M₃) := by
  have hclosed : IsClosed (specialOrthogonalGroup (Fin 3) ℝ : Set M₃) := by
    change IsClosed {A : M₃ | A ∈ specialOrthogonalGroup (Fin 3) ℝ}
    simp only [mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact (isClosed_eq (by fun_prop : Continuous (fun A : M₃ => Aᵀ * A))
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  refine (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).matrix.of_isClosed_subset hclosed ?_
  intro A hA i j
  have h : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hA).1
  have hsum : (∑ k : Fin 3, A k j ^ 2) = 1 := by
    have h' := congrArg (fun B : M₃ => B j j) h
    simpa [Matrix.mul_apply, Matrix.one_apply, pow_two] using h'
  have hentry : A i j ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

private theorem orbit_eq_of_rotation (X θ : M₃)
    (hθ : θ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hθ2 : θ * θ = 1) :
    orbit (θ * X * θᵀ) = orbit X := by
  have hprod (g : M₃) : g * (θ * X * θᵀ) * gᵀ = (g * θ) * X * (g * θ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  apply Set.Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨g * θ, (specialOrthogonalGroup _ _).mul_mem hg hθ, (hprod g).symm⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨g * θ, (specialOrthogonalGroup _ _).mul_mem hg hθ, ?_⟩
    change (g * θ) * (θ * X * θᵀ) * (g * θ)ᵀ = g * X * gᵀ
    rw [hprod, Matrix.mul_assoc g, hθ2, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_418225.main := by
  let X : M₃ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  let θ : M₃ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
  have hx : Xᵀ = -X := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X]
  have hθT : θᵀ = θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [θ]
  have hθ2 : θ * θ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [θ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.cons_val_two]
  have hθ : θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', hθT, hθ2]
    exact ⟨rfl, by norm_num [θ, Matrix.det_fin_three, Matrix.cons_val_two]⟩
  have hneg : θ * X * θᵀ = -X := by
    rw [hθT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [θ, X, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hneg' : θ * (-X) * θᵀ = -(-X) := by
    rw [mul_neg, neg_mul, hneg]
  have hskewNeg : (-X)ᵀ = -(-X) := by rw [Matrix.transpose_neg, hx]
  have hsame : orbit (-X) = orbit X := by
    rw [← hneg]
    exact orbit_eq_of_rotation X θ hθ hθ2
  have hclosed : IsClosed (orbit X) :=
    (compactRotations.image (by fun_prop : Continuous (fun g : M₃ => g * X * gᵀ))).isClosed
  have hneq : X ≠ -X := by
    intro h
    have he := congrArg (fun A : M₃ => A 0 2) h
    norm_num [X, Matrix.cons_val_two] at he
  refine ⟨X, θ, hx, hθ, hθ2, hclosed, ?_, ?_⟩
  · rintro ⟨ab, _, huniq⟩
    have h₁ : Suitable (orbit X) {A | Aᵀ = -A} {0} (X, 0) :=
      ⟨hx, rfl, Commute.zero_right X, by simp⟩
    have h₂ : Suitable (orbit X) {A | Aᵀ = -A} {0} (-X, 0) :=
      ⟨hskewNeg, rfl, Commute.zero_right (-X), by simpa using hsame⟩
    exact hneq (congrArg Prod.fst ((huniq _ h₁).trans (huniq _ h₂).symm))
  · rintro ⟨ab, _, huniq⟩
    have h₀ : (0 : M₃) ∈ {A | Aᵀ = -A ∧ θ * A * θᵀ = A} := by simp
    have h₁ : Suitable (orbit X)
        {A | Aᵀ = -A ∧ θ * A * θᵀ = A}
        {A | Aᵀ = -A ∧ θ * A * θᵀ = -A} (0, X) :=
      ⟨h₀, ⟨hx, hneg⟩, Commute.zero_left X, by simp⟩
    have h₂ : Suitable (orbit X)
        {A | Aᵀ = -A ∧ θ * A * θᵀ = A}
        {A | Aᵀ = -A ∧ θ * A * θᵀ = -A} (0, -X) :=
      ⟨h₀, ⟨hskewNeg, hneg'⟩, Commute.zero_left (-X), by simpa using hsame⟩
    exact hneq (congrArg Prod.snd ((huniq _ h₁).trans (huniq _ h₂).symm))
