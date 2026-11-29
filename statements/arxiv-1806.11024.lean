import Mathlib

namespace OMA.S_arxiv_1806_11024

open Matrix MvPolynomial
open scoped BigOperators Function

abbrev Poly (K : Type) [CommSemiring K] (m : ℕ) := MvPolynomial (Fin m) K

/-- The generator acts on the coordinate variables by a linear substitution. -/
noncomputable def sigma {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    Poly K m →ₐ[K] Poly K m :=
  aeval fun i => ∑ j, C (A i j) * X j

noncomputable def delta {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) :
    Poly K m → Poly K m := fun f => sigma A f - f

def jordanStep (R : Type) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val = i.val + 1 then 1 else 0

/-- The inverse generator on the target module has the indicated Jordan block,
so simultaneous invariance is equivalent to the equation below. -/
def IsCovariant {K : Type} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (f : Fin n → Poly K m) : Prop :=
  ∀ i, sigma A (f i) = ((1 + jordanStep (Poly K m) n) *ᵥ f) i

/-- Proposition 3 of Jonathan Elmer, *Modular Covariants of Cyclic Groups of
Order p*, arXiv:1806.11024. The coefficients of a covariant with indecomposable
target of dimension n are the successive differences of one polynomial
annihilated by the n-th difference. -/
theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [CharP K p]
      (m n : ℕ), n + 1 ≤ p → ∀ (A : Matrix (Fin m) (Fin m) K),
      (∀ f, ((sigma A : Poly K m → Poly K m)^[p]) f = f) →
      ∀ f : Fin (n + 1) → Poly K m, IsCovariant A f ↔
        ∃ g : Poly K m, ((delta A)^[n + 1]) g = 0 ∧
          ∀ i, f i = ((delta A)^[i.val]) g := by
  sorry

end OMA.S_arxiv_1806_11024
