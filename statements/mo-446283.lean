import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/446283 -/

namespace OMA.S_mo_446283

open scoped BigOperators

/-- Count individual subtractions until the two positive entries agree. Swapping
the entries to put the larger one first does not count as a subtraction. -/
def subtractions (a b : ℕ) : ℕ :=
  if b = 0 then 0
  else if a = b then 0
  else if a < b then subtractions b a
  else 1 + subtractions (a - b) b
termination_by (a + b, b)
decreasing_by
  · rw [add_comm b a]
    exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- Sum of the quotients in the division algorithm, including its final exact division. -/
def quotientSum (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0
  else a / b + quotientSum b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- For the uniform distribution on coprime positive pairs summing to n, the mean
number of individual subtractions is the mean Euclidean quotient sum minus one.
The mean is at least k whenever n exceeds 2 to the power k. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      let pairs := (Finset.Ico 1 n).filter (fun a => a.Coprime (n - a))
      let mean := (∑ a ∈ pairs, (subtractions a (n - a) : ℝ)) / (pairs.card : ℝ)
      mean + 1 = (∑ a ∈ pairs, (quotientSum a (n - a) : ℝ)) / (pairs.card : ℝ) ∧
        ∀ k : ℕ, 2 ^ k < n → (k : ℝ) ≤ mean := by sorry

end OMA.S_mo_446283
