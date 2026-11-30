import OMAStatements.S_mo_227873

open scoped Matrix.Norms.Frobenius
open OMA.S_mo_227873

theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  classical
  intro 𝕜 _ m n A B ε δ hε hδ hAB
  have attain (X : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) (hr : 0 ≤ r) :
      ∃ Y : Matrix (Fin m) (Fin n) 𝕜, dist X Y ≤ r ∧ Y.rank = toleranceRank X r hr := by
    unfold toleranceRank
    exact Nat.find_spec (p := fun k => ∃ Y : Matrix (Fin m) (Fin n) 𝕜,
      dist X Y ≤ r ∧ Y.rank = k) _
  have minRank (X Y : Matrix (Fin m) (Fin n) 𝕜) (r : ℝ) (hr : 0 ≤ r)
      (h : dist X Y ≤ r) : toleranceRank X r hr ≤ Y.rank := by
    unfold toleranceRank
    exact Nat.find_min' _ ⟨Y, h, rfl⟩
  have perturb (X Y : Matrix (Fin m) (Fin n) 𝕜) (h : dist X Y ≤ δ) :
      toleranceRank X (ε + δ) (add_nonneg hε hδ) ≤ toleranceRank Y ε hε := by
    obtain ⟨Z, hYZ, hZ⟩ := attain Y ε hε
    rw [← hZ]
    apply minRank
    exact (dist_triangle X Y Z).trans (by linarith)
  refine ⟨?_, perturb A B hAB, perturb B A (by simpa [dist_comm] using hAB)⟩
  obtain ⟨Z, hAZ, hZ⟩ := attain A 0 le_rfl
  have hEq : A = Z := dist_eq_zero.mp (le_antisymm hAZ dist_nonneg)
  exact hZ.symm.trans (congrArg Matrix.rank hEq.symm)
