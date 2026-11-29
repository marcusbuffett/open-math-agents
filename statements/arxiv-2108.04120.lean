import Mathlib

/-!
# Positive definite invariant matrices

Cameron Franc, *Eisenstein metrics*, Proposition 2.7.
https://arxiv.org/abs/2108.04120

Write U for the value of the representation at −I. This is the only
value used in the proposition. The congruence is expressed with the
conjugate transpose, using the conjugate of the paper's invertible
matrix as the universally quantified change of coordinates.
-/

namespace OMA.S_arxiv_2108_04120

open Matrix ComplexOrder

def PositiveInvariant {d : ℕ} (U H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  H.PosDef ∧ Uᴴ * H * U = H

theorem main : ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ),
    Uᴴ * U = 1 →
    PositiveInvariant U 1 ∧
    (∀ H K, PositiveInvariant U H → PositiveInvariant U K →
      PositiveInvariant U (H + K)) ∧
    (∀ (t : ℝ) H, 0 < t → PositiveInvariant U H → PositiveInvariant U (t • H)) ∧
    (∀ H G, PositiveInvariant U H → IsUnit G → (Gᴴ * H * G).PosDef) := by
  sorry

end OMA.S_arxiv_2108_04120
