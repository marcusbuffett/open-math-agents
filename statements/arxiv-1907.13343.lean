import Mathlib

namespace OMA.S_arxiv_1907_13343

/-- A circuit which is also a maximal proper flat. -/
def IsCircuitHyperplane {n : ℕ} (M : Matroid (Fin n)) (A : Finset (Fin n)) : Prop :=
  M.IsCircuit (A : Set (Fin n)) ∧ M.IsFlat (A : Set (Fin n)) ∧
    (A : Set (Fin n)) ≠ M.E ∧
    ∀ F, M.IsFlat F → (A : Set (Fin n)) ⊆ F → F = (A : Set (Fin n)) ∨ F = M.E

/-- In a sparse paving matroid the nonbases of the matroid's rank are
exactly the circuit-hyperplanes, and these have cardinality equal to the rank. -/
structure SparsePavingPresentation (n : ℕ) where
  matroid : Matroid (Fin n)
  ground : matroid.E = Set.univ
  rank : ℕ
  circuitHyperplanes : Finset (Finset (Fin n))
  circuits_exact : ∀ A, A ∈ circuitHyperplanes ↔ IsCircuitHyperplane matroid A
  circuits_card : ∀ A ∈ circuitHyperplanes, A.card = rank
  bases_exact : ∀ A : Finset (Fin n),
    matroid.IsBase (A : Set (Fin n)) ↔ A.card = rank ∧ A ∉ circuitHyperplanes

/-- Labels of the ordered circuit-hyperplanes that contain an element. -/
def pattern {n k : ℕ} (C : Fin k → Finset (Fin n)) (x : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun i => x ∈ C i

/-- The table of Venn cell cardinalities of the ordered circuit-hyperplanes. -/
def cellSizes {n k : ℕ} (C : Fin k → Finset (Fin n)) (I : Finset (Fin k)) : ℕ :=
  Fintype.card {x : Fin n // pattern C x = I}

/-- Proposition 2.2 of Dillon Mayhew, Mike Newman, and Geoff Whittle,
*Fractal Classes of Matroids*, arXiv:1907.13343. Sparse paving matroids with k
circuit-hyperplanes are isomorphic exactly when some orderings of those
circuit-hyperplanes give equal Venn cell cardinalities. -/
theorem main :
    ∀ (n k : ℕ), 0 < n → 0 < k → ∀ (M N : SparsePavingPresentation n),
      M.circuitHyperplanes.card = k → N.circuitHyperplanes.card = k →
      ((∃ e : Equiv.Perm (Fin n), ∀ A : Finset (Fin n),
        M.matroid.IsBase (A : Set (Fin n)) ↔
          N.matroid.IsBase ((A.map e.toEmbedding : Finset (Fin n)) : Set (Fin n))) ↔
      ∃ (a : Fin k ≃ M.circuitHyperplanes) (b : Fin k ≃ N.circuitHyperplanes),
        cellSizes (fun i => (a i).val) = cellSizes (fun i => (b i).val)) := by
  sorry

end OMA.S_arxiv_1907_13343
