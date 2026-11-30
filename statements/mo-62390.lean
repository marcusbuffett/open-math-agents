import Mathlib

/-!
# On a tentative generalization of the Schmidt decomposition

Source: https://mathoverflow.net/questions/62390
Credit: @marcusbuffett

A Hermitian positive definite Gram form on the coefficient space
represents the Gram matrix of the independent vectors in the post.
The assertion asks whether the required change of basis always exists.
-/

namespace OMA.S_mo_62390

open scoped ComplexOrder

abbrev Ix (n : ℕ) := Fin n × Fin n

def gram {n : ℕ} (G : Matrix (Ix n) (Ix n) ℂ) (u v : Ix n → ℂ) : ℂ :=
  ∑ p, ∑ q, star (u p) * G p q * v q

def transformed {n : ℕ} (X : (Matrix (Fin n) (Fin n) ℂ)ˣ) (k : Fin n)
    (p : Ix n) : ℂ :=
  X.val k p.1 * X.inv p.2 k

theorem main :
    ∀ (n : ℕ) (G : Matrix (Ix n) (Ix n) ℂ),
      G.IsHermitian → (∀ u : Ix n → ℂ, u ≠ 0 → 0 < (gram G u u).re) →
      ∃ X : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        (∀ a b, a ≠ b → gram G (transformed X a) (transformed X b) = 0) ∧
        (∀ a, 0 < (gram G (transformed X a) (transformed X a)).re) := by
  sorry

end OMA.S_mo_62390
