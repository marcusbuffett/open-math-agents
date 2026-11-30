import OMAStatements.S_mo_371902

open Matrix OMA.S_mo_371902
open scoped BigOperators

private theorem trace_diag_product {n : ℕ}
    (a b : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    trace (diagonal a * W * diagonal b * Wᵀ) =
      ∑ i, ∑ j, (W i j) ^ 2 * (a i * b j) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = trace (A * A) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A = U * D * Uᵀ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  calc
    ∑ i, (hA.eigenvalues i) ^ 2 = trace (D * D) := by
      simp [D, Matrix.diagonal_mul_diagonal, pow_two]
    _ = trace (U * D * Uᵀ * (U * D * Uᵀ)) := by
      symm
      rw [show U * D * Uᵀ * (U * D * Uᵀ) = U * (D * (Uᵀ * (U * (D * Uᵀ)))) by
        simp only [Matrix.mul_assoc]]
      rw [← Matrix.mul_assoc Uᵀ U, hU, one_mul, Matrix.trace_mul_comm,
        Matrix.mul_assoc D (D * Uᵀ), Matrix.mul_assoc D Uᵀ, hU, mul_one]
    _ = trace (A * A) := by rw [hdiag]

private theorem spectral_error {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
      ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  let W := Uᵀ * V
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  let D := diagonal a
  let E := diagonal b
  have transA : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have transB : Bᵀ = B := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have hdiagA : A = U * D * Uᵀ := by
    simpa [U, D, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  have hdiagB : B = V * E * Vᵀ := by
    simpa [V, E, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hB.spectral_theorem
  have horth (H : Matrix.unitaryGroup (Fin n) ℝ) :
      (H : Matrix (Fin n) (Fin n) ℝ)ᵀ * H = 1 ∧
        (H : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    constructor
    · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_star_mul_self H
    · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self H
  have hWleft : W * Wᵀ = 1 := by
    rw [show Wᵀ = Vᵀ * U by simp [W, Matrix.transpose_mul]]
    dsimp [W]
    rw [Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc V, (horth hB.eigenvectorUnitary).2,
      one_mul, (horth hA.eigenvectorUnitary).1]
  have hWright : Wᵀ * W = 1 := by
    rw [show Wᵀ = Vᵀ * U by simp [W, Matrix.transpose_mul]]
    dsimp [W]
    rw [Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc U, (horth hA.eigenvectorUnitary).2,
      one_mul, (horth hB.eigenvectorUnitary).1]
  let P : Matrix (Fin n) (Fin n) ℝ := of fun i j => (W i j) ^ 2
  have hP : P ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _, ?_, ?_⟩
    · intro i
      have hi := congrFun (congrFun hWleft i) i
      simpa [P, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hi
    · intro j
      have hj := congrFun (congrFun hWright j) j
      simpa [P, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hj
  have crossTrace : trace (A * B) = ∑ i, ∑ j, P i j * (a i * b j) := by
    change trace (A * B) = ∑ i, ∑ j, W i j ^ 2 * (a i * b j)
    rw [hdiagA, hdiagB, ← trace_diag_product]
    rw [show Wᵀ = Vᵀ * U by simp [W, Matrix.transpose_mul]]
    rw [show U * D * Uᵀ * (V * E * Vᵀ) = U * (D * (Uᵀ * (V * (E * Vᵀ)))) by
      simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm]
    simp only [W, Matrix.mul_assoc]
    rfl
  obtain ⟨w, hw₀, hw₁, hwP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  let L (M : Matrix (Fin n) (Fin n) ℝ) := ∑ i, ∑ j, M i j * (a i * b j)
  have hentry (i j : Fin n) :
      P i j = ∑ σ : Equiv.Perm (Fin n), w σ * σ.permMatrix ℝ i j := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hwP.symm
  have hL : L P = ∑ σ : Equiv.Perm (Fin n), w σ * L (σ.permMatrix ℝ) := by
    simp only [L, hentry, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (γ := Equiv.Perm (Fin n))]
    congr 1
    ext σ
    rw [Finset.sum_comm]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), L P ≤ L (σ.permMatrix ℝ) := by
    obtain ⟨σ, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun σ : Equiv.Perm (Fin n) => L (σ.permMatrix ℝ))
        Finset.univ_nonempty
    refine ⟨σ, ?_⟩
    calc
      L P = ∑ τ : Equiv.Perm (Fin n), w τ * L (τ.permMatrix ℝ) := hL
      _ ≤ ∑ τ : Equiv.Perm (Fin n), w τ * L (σ.permMatrix ℝ) :=
        Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hmax τ hτ) (hw₀ τ)
      _ = L (σ.permMatrix ℝ) := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hperm : L (σ.permMatrix ℝ) = ∑ i, a i * b (σ i) := by
    simp [L, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]
  have hfrob : (∑ i, ∑ j, (A i j - B i j) ^ 2) = trace ((A - B) * (A - B)) := by
    have hs (i j : Fin n) : (A - B) j i = (A - B) i j := by
      have hh : (A - B)ᵀ = A - B := by rw [Matrix.transpose_sub, transA, transB]
      exact congrFun (congrFun hh i) j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    congr 1
    ext i
    congr 1
    ext j
    rw [hs i j, pow_two, Matrix.sub_apply]
  have hcross : trace (A * B) ≤ ∑ i, a i * b (σ i) := by rw [crossTrace, ← hperm]; exact hσ
  refine ⟨σ, ?_⟩
  change (∑ i, (a i - b (σ i)) ^ 2) ≤ _
  have hsq : (∑ i, (a i - b (σ i)) ^ 2) =
      (∑ i, (a i) ^ 2) + (∑ i, (b i) ^ 2) - 2 * ∑ i, a i * b (σ i) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ (fun i => b i ^ 2)]
    ring
  rw [hsq, hfrob, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  have ha := quadratic_trace A hA
  have hb := quadratic_trace B hB
  change (∑ i, a i ^ 2) = _ at ha
  change (∑ i, b i ^ 2) = _ at hb
  rw [ha, hb]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by
  intro n block A hA
  let B := blockApprox block A
  have hB : B.IsHermitian := by
    have hh : Aᵀ = A := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have h' : A j i = A i j := congrFun (congrFun hh i) j
    simp [B, blockApprox, Matrix.transpose_apply, h', eq_comm (a := block j)]
  obtain ⟨σ, hσ⟩ := spectral_error A B hA hB
  refine ⟨hB, σ, hσ.trans_eq ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : block i = block j <;> simp [B, blockApprox, hij]
