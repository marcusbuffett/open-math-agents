import Mathlib

/-!
# Can this set of equations be solved explicitly for algebraic curves?

Source: https://mathoverflow.net/questions/270221
Credit: @marcusbuffett

Use the two displayed rational equations on their Laurent domain. The
criterion uses only polynomial arithmetic in the coefficients after
specializing x and y. A common factor in z gives an admissible root
exactly when it does not divide a sufficiently high power of the
polynomial defining the excluded values 0, x and 1.
-/

open Polynomial

namespace OMA.S_mo_270221

noncomputable def clear (u v : ℂ[X]) (e : ℤ) : ℂ[X] :=
  u * X ^ (-e).toNat - v * X ^ e.toNat

theorem main : ∀ (C₁₁ C₁₂ C₂₂ : ℕ) (x y : ℂ), x ≠ 0 →
    let e : ℤ := 1 - (C₁₁ : ℤ) + C₁₂
    let f : ℤ := (C₁₁ : ℤ) - 1 - 2 * C₁₂ + C₂₂
    let A : ℂ := (-1) ^ C₁₁ * x ^ C₁₁
    let B : ℂ := (-1 : ℂ) ^ ((C₂₂ : ℤ) - C₁₁) * x ^ ((C₁₂ : ℤ) - C₁₁)
    let P := clear (C y * (X - C x)) (C A) e
    let Q := clear (X - 1) (C B * (C x - X)) f
    let G := EuclideanDomain.gcd P Q
    let R : ℂ[X] := X * (X - C x) * (X - 1)
    (∃ z : ℂ, z ≠ 0 ∧ z ≠ x ∧ z ≠ 1 ∧
      y = A * z ^ e / (z - x) ∧ 1 = B * (x - z) * z ^ f / (z - 1)) ↔
      ¬ G ∣ R ^ G.natDegree := by
  sorry

end OMA.S_mo_270221
