import OMAStatements.S_mo_299949
import Mathlib

open Matrix

private theorem diag_formula {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ)
    (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i =
      ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul]
  calc
    _ = (lam j : ℂ) * (W i j * star (W i j)) := by ring
    _ = _ := by
      change (lam j : ℂ) * (W i j * (starRingEnd ℂ) (W i j)) = _
      rw [Complex.mul_conj]

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW, hproj, hd⟩
    let U := Bᴴ * W
    have hBU : B * U = W := by
      dsimp [U]
      rw [← Matrix.mul_assoc, ← hproj, Matrix.mul_assoc, hW, Matrix.mul_one]
    have hu₁ : Uᴴ * U = 1 := by
      calc
        _ = Wᴴ * (B * U) := by simp [U, Matrix.mul_assoc]
        _ = _ := by rw [hBU, hW]
    have hu₂ : U * Uᴴ = 1 := by
      calc
        _ = Bᴴ * ((W * Wᴴ) * B) := by simp [U, Matrix.mul_assoc]
        _ = 1 := by rw [hproj, Matrix.mul_assoc, hB, Matrix.mul_one, hB]
    refine ⟨U, hu₁, hu₂, fun i => ?_⟩
    rw [hBU]
    apply Complex.ofReal_injective
    exact (hd i).symm.trans (diag_formula W lam i)
  · rintro ⟨U, hu₁, hu₂, hd⟩
    let W := B * U
    have hw₁ : Wᴴ * W = 1 := by
      calc
        _ = Uᴴ * ((Bᴴ * B) * U) := by simp [W, Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.one_mul, hu₁]
    have hw₂ : W * Wᴴ = B * Bᴴ := by
      calc
        _ = B * ((U * Uᴴ) * Bᴴ) := by simp [W, Matrix.mul_assoc]
        _ = _ := by rw [hu₂, Matrix.one_mul]
    refine ⟨W, hw₁, hw₂, fun i => ?_⟩
    rw [diag_formula]
    exact congrArg Complex.ofReal (hd i).symm
