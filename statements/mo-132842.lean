import Mathlib

/-!
# "Spectral decomposition" action on the unitary group

Source: https://mathoverflow.net/questions/132842
Credit: @marcusbuffett

The unitary eigenvector matrix does not define a unique map. For every
positive dimension, every unitary matrix is an allowed first iterate
at the identity. Even imposing a deterministic selection rule leaves
both a fixed orbit and a two-cycle possible from the identity. The
two choices also give different characteristic polynomials at the
first iterate.
-/

namespace OMA.S_mo_132842

open Matrix

abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ

def IsEigenbasis {n : ℕ} (A V : U n) : Prop :=
  IsDiag (star (V : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) *
    (V : Matrix (Fin n) (Fin n) ℂ))

theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ V : U n, IsEigenbasis 1 V) ∧
      (∀ chooseBasis : U n → U n, (∀ A, IsEigenbasis A (chooseBasis A)) →
        ∃ fixed twoCycle : U n → U n,
          (∀ A, IsEigenbasis A (fixed A)) ∧ (∀ A, IsEigenbasis A (twoCycle A)) ∧
          fixed 1 = 1 ∧ twoCycle 1 ≠ 1 ∧ twoCycle (twoCycle 1) = 1 ∧
          (fixed 1 : Matrix (Fin n) (Fin n) ℂ).charpoly ≠
            (twoCycle 1 : Matrix (Fin n) (Fin n) ℂ).charpoly) := by
  sorry

end OMA.S_mo_132842
