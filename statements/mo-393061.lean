import Mathlib

/-!
# What goes wrong with this alternate proof of Dirichlet's Theorem?

Source: https://mathoverflow.net/questions/393061
Credit: @marcusbuffett

Use the first five primes, modulus two and residue zero in the proposed
diagonal action. The invariant monomials form a free module over the
primary monomials x₀, x₁², x₂², x₃², x₄². The exponent normal form below
gives its monomial basis. This rank is eight, even though the ambient
space of polynomials of degree at most one has dimension only six.
-/

open scoped BigOperators

namespace OMA.S_mo_393061

def weight (e : Fin 5 → ℕ) : ℕ :=
  2 * e 0 + 3 * e 1 + 5 * e 2 + 7 * e 3 + 11 * e 4

def primary (q : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun i => if i = 0 then q i else 2 * q i

def residue : Finset (Fin 5 → Fin 2) :=
  Finset.univ.filter fun r => r 0 = 0 ∧ Even (weight fun i => (r i).val)

theorem main :
    (∀ e : Fin 5 → ℕ, Even (weight e) ↔
      ∃! p : (Fin 5 → ℕ) × (Fin 5 → Fin 2),
        p.2 ∈ residue ∧ ∀ i, e i = primary p.1 i + (p.2 i).val) ∧
    residue.card > 1 + Fintype.card (Fin 5) := by
  sorry

end OMA.S_mo_393061
