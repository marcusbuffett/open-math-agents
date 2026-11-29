import OMAStatements.S_mo_424041
import Mathlib

open OMA.S_mo_424041

namespace Proof_mo_424041

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin k) ℝ),
    (A * A.transpose).rank = k → (A * A.transpose).mulVec (fun _ => 1) = 0 →
    ∀ x : Fin k → ℝ, (∀ i, 0 ≤ A.mulVec x i) → x = 0 := by
  intro n k A hr hs x hx
  have hone : (fun _ : Fin n => (1:ℝ)) ∈ LinearMap.ker
      (A.transpose.transpose * A.transpose).mulVecLin := by
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.transpose_transpose] using hs
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at hone
  change A.transpose.mulVec (fun _ => 1) = 0 at hone
  rw [Matrix.mulVec_transpose] at hone
  have hsum : dotProduct (fun _ => (1:ℝ)) (A.mulVec x) = 0 := by
    rw [Matrix.dotProduct_mulVec, hone]; simp
  simp only [dotProduct, one_mul] at hsum
  have hz : A.mulVec x = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hsum i (Finset.mem_univ i)
  have hur := Matrix.rank_mul_le_left A A.transpose
  have hl := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hl
  have hk : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
    change (A * A.transpose).rank ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) at hur
    rw [hr] at hur
    simp at hl
    omega
  have hm : x ∈ LinearMap.ker A.mulVecLin := hz
  rwa [Submodule.finrank_eq_zero.mp hk, Submodule.mem_bot] at hm

end Proof_mo_424041

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := Proof_mo_424041.main
