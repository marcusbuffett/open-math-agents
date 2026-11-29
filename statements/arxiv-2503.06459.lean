import Mathlib

namespace OMA.S_arxiv_2503_06459

open MeasureTheory
open scoped Matrix

/-- The free coordinates of a Gelfand–Tsetlin triangular array. Depth zero is the fixed top row. -/
abbrev Cell (n : ℕ) :=
  { ij : Fin n × Fin (n + 1) // (ij.1 : ℕ) + (ij.2 : ℕ) < n }

noncomputable def rowEntry {n : ℕ} (parts : Fin (n + 1) → ℝ) (z : Cell n → ℝ) (depth j : ℕ) : ℝ :=
  match depth with
  | 0 => if h : j < n + 1 then parts ⟨j, h⟩ else 0
  | d + 1 => if h : d + j < n then z ⟨(⟨d, by omega⟩, ⟨j, by omega⟩), h⟩ else 0

def gt {n : ℕ} (parts : Fin (n + 1) → ℝ) : Set (Cell n → ℝ) :=
  { z | ∀ p : Cell n, rowEntry parts z p.val.1 (p.val.2 + 1 : ℕ) ≤ z p ∧
                      z p ≤ rowEntry parts z p.val.1 p.val.2 }

noncomputable def weights {n : ℕ} (parts : Fin (n + 1) → ℝ) (z : Cell n → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i => (∑ j ∈ Finset.range (i.val + 1), rowEntry parts z (n - i.val) j) -
    (∑ j ∈ Finset.range i.val, rowEntry parts z (n - i.val + 1) j)

noncomputable def schurIntegral {n : ℕ} (parts x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ z in gt parts, Real.exp (x ⬝ᵥ weights parts z)

/--
Hariharan Narayanan and Piyush Srivastava, *Deterministically approximating
the volume of a Kostka polytope*, Proposition 3.1
(https://arxiv.org/abs/2503.06459).

For a partition with distinct parts and a nonnegative vector in the relative
interior of its Schur–Horn polytope, the logarithm of the continuous Schur
integral minus the pairing with that vector is convex.
-/
theorem main : ∀ (n : ℕ), 3 ≤ n + 1 → ∀ parts μ : Fin (n + 1) → ℝ,
    StrictAnti parts → (∀ i, 0 ≤ parts i) → (∀ i, 0 ≤ μ i) →
    μ ∈ intrinsicInterior ℝ
      (convexHull ℝ (Set.range (fun σ : Equiv.Perm (Fin (n + 1)) => parts ∘ σ))) →
    ConvexOn ℝ Set.univ (fun x => Real.log (schurIntegral parts x) - x ⬝ᵥ μ) := by sorry

end OMA.S_arxiv_2503_06459
