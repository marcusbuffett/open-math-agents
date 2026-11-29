import Mathlib

namespace OMA.S_arxiv_1803_08417

/-- Propositions 2.3.4 and 2.3.5 of Ben Blum-Smith, *Two inquiries about finite
groups and well-behaved quotients* (https://arxiv.org/abs/1803.08417).
For a finite group acting by graded algebra automorphisms on a finitely
generated algebra over a Noetherian base, the algebra is finite over its
invariants and the invariants are finitely generated over the base. -/
theorem main :
    ∀ (A R G : Type) [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
      [Algebra.FiniteType A R] [Group G] [Finite G] [MulSemiringAction G R]
      [SMulCommClass G A R] (grade : ℕ → Submodule A R) [GradedAlgebra grade],
      (∀ (g : G) (i : ℕ) (x : R), x ∈ grade i → g • x ∈ grade i) →
      Module.Finite (FixedPoints.subalgebra A R G) R ∧
        Algebra.FiniteType A (FixedPoints.subalgebra A R G) := by
  sorry

end OMA.S_arxiv_1803_08417
