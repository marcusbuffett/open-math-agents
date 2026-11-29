import Mathlib

namespace OMA.S_arxiv_2609_36629

open scoped Matrix

def imagUnit : GaussianInt := ⟨0, 1⟩

def standardCusps : Fin 6 → Fin 2 → GaussianInt :=
  ![![1, 0], ![0, 1], ![1, 1], ![imagUnit, 1], ![1 + imagUnit, 1], ![1, 1 - imagUnit]]

/--
Devendra Tiwari and Helena Verrill, *Farey Symbols for the Picard Group
PSL₂(ℤ[i])*, Proposition 5.2 (https://arxiv.org/abs/2609.36629).

A determinant-one matrix transforms the six standard homogeneous cusp
vectors by the indicated combinations of its columns. The second
coordinates are the corresponding Gaussian denominators. Two such
matrices with the same bottom row differ by a unique left translation.
-/
theorem main : ∀ a b c d : GaussianInt, (!![a, b; c, d]).det = 1 →
    let g : Matrix (Fin 2) (Fin 2) GaussianInt := !![a, b; c, d]
    let u : Fin 2 → GaussianInt := ![a, c]
    let v : Fin 2 → GaussianInt := ![b, d]
    (fun j => g *ᵥ standardCusps j) =
      ![u, v, u + v, imagUnit • u + v, (1 + imagUnit) • u + v, u + (1 - imagUnit) • v] ∧
    (fun j => (g *ᵥ standardCusps j) 1) =
      ![c, d, c + d, imagUnit * c + d, (1 + imagUnit) * c + d, c + (1 - imagUnit) * d] ∧
    ∀ a' b' : GaussianInt, (!![a', b'; c, d]).det = 1 →
      ∃! t : GaussianInt, !![a', b'; c, d] = !![1, t; 0, 1] * g := by sorry

end OMA.S_arxiv_2609_36629
