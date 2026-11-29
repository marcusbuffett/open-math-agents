import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2307_02515

def AlmostConverges {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : ℕ → X) (a : X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
    ‖((m + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ Finset.range (m + 1), u (n + i)) - a‖ < ε

/-- Theorem 3.8 of M. del Carmen Listán-García and María Pilar Romero de la Rosa,
*Korovkin-type approximation results through summability methods in the Applied Science*
(https://arxiv.org/abs/2307.02515). Almost summability in a Banach lattice
preserves the order inequalities of Definition 2.2. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
      [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X],
      ∀ (w x y z : ℕ → X) (a b c d : X) (C : ℝ), 0 < C →
        (∀ i, -(C • ((x i - b) + (y i - c) + (z i - d))) < w i - a ∧
          w i - a < C • ((x i - b) + (y i - c) + (z i - d))) →
        AlmostConverges x b → AlmostConverges y c → AlmostConverges z d →
        AlmostConverges w a := by
  sorry

end OMA.S_arxiv_2307_02515
