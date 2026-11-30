import Mathlib

/-!
# Optimal transport between two matrices

Source: https://mathoverflow.net/questions/453086
Credit: @marcusbuffett

View the entries of the two matrices as probability masses on their common
grid, with any ground metric on the grid (for example Manhattan distance).
The transport distance is the attained minimum of a linear cost over
nonnegative transport plans with the two matrices as marginals. The minimum
is zero exactly when the matrices agree.
-/

open scoped BigOperators

namespace OMA.S_mo_453086

def Plans {I : Type} [Fintype I] (p q : I → ℝ) : Set (I → I → ℝ) :=
  {a | (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j = p i) ∧ (∀ j, ∑ i, a i j = q j)}

noncomputable def cost {I : Type} [Fintype I] [MetricSpace I] (a : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, dist i j * a i j

theorem main : ∀ (I J : Type) [Fintype I] [Fintype J] [MetricSpace (I × J)]
    (p q : I × J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1),
    ∃ a ∈ Plans p q, IsMinOn cost (Plans p q) a ∧ (cost a = 0 ↔ p = q) := by
  sorry

end OMA.S_mo_453086
