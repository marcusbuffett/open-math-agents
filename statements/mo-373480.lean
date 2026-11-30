import Mathlib

/-!
# Is $X$ closed in $Aut_{\mathbb{C}(t)}(\mathbb{C}(t)[x_1,\ldots, x_n])$?

Source: https://mathoverflow.net/questions/373480
Credit: @marcusbuffett

The closure test is expressed using the neighbourhood basis of agreement
on the images of the variables modulo powers of the variable ideal.
A derivation over the rational function field comes from the polynomial
coefficient ring exactly when its values on the variables do.
-/

namespace OMA.S_mo_373480

open MvPolynomial

abbrev B (n : ℕ) := MvPolynomial (Fin n) (RatFunc ℂ)
abbrev Aut (n : ℕ) := B n ≃ₐ[RatFunc ℂ] B n
abbrev Der (n : ℕ) := Derivation (RatFunc ℂ) (B n) (B n)

def IntegralCoeffs {n : ℕ} (p : B n) : Prop :=
  p ∈ Set.range (MvPolynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)))

def Near {n : ℕ} (k : ℕ) (φ ψ : Aut n) : Prop :=
  ∀ i, φ (X i) - ψ (X i) ∈ idealOfVars (Fin n) (RatFunc ℂ) ^ k

theorem main :
    ∀ n,
      (∀ (f : B n) (ψ : Aut n),
        (∀ k, ∃ φ : Aut n, Near k φ ψ ∧ IntegralCoeffs (φ f)) →
        IntegralCoeffs (ψ f)) ∧
      (∀ (D : Der n) (ψ : Aut n),
        (∀ k, ∃ φ : Aut n, Near k φ ψ ∧ ∀ i, IntegralCoeffs (φ (D (φ.symm (X i))))) →
        ∀ i, IntegralCoeffs (ψ (D (ψ.symm (X i))))) := by
  sorry

end OMA.S_mo_373480
