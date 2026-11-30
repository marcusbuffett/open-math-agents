import Mathlib

/-!
# Can one optimize the probability that an identity is satisfied until the probability is $1$?

Source: https://mathoverflow.net/questions/321799
Credit: @marcusbuffett
-/

namespace OMA.S_mo_321799

open scoped BigOperators

def unaryScore {X : Type*} [Fintype X] [DecidableEq X] (f : X → X) : ℕ :=
  (Finset.univ.filter fun x => f (f x) ≠ f x).card

abbrev Tables := Bool → Bool → Bool → Bool

/-- The eight lattice-identity failure probabilities on a two-element carrier,
scaled by the common denominator eight. The outer Boolean selects the operation. -/
def latticeScore (t : Tables) : ℕ :=
  let a := t false
  let b := t true
  let fail (x y : Bool) := if x = y then 0 else (1 : ℕ)
  4 * (∑ x : Bool, (fail (a x x) x + fail (b x x) x)) +
  2 * (∑ xy : Bool × Bool, (
    fail (a xy.1 xy.2) (a xy.2 xy.1) + fail (b xy.1 xy.2) (b xy.2 xy.1) +
    fail (b (a xy.1 xy.2) xy.1) xy.1 + fail (a (b xy.1 xy.2) xy.1) xy.1)) +
  (∑ xyz : Bool × Bool × Bool, (
    fail (a (a xyz.1 xyz.2.1) xyz.2.2) (a xyz.1 (a xyz.2.1 xyz.2.2)) +
    fail (b (b xyz.1 xyz.2.1) xyz.2.2) (b xyz.1 (b xyz.2.1 xyz.2.2))))

def changes (t u : Tables) : ℕ :=
  (Finset.univ.filter fun xyz : Bool × Bool × Bool =>
    t xyz.1 xyz.2.1 xyz.2.2 ≠ u xyz.1 xyz.2.1 xyz.2.2).card

/-- Unary idempotence is a convergent family on arbitrary finite carriers.
The lattice score from the question can have a positive local minimum. -/
theorem main :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (f : X → X),
      (∀ x a, unaryScore f ≤ unaryScore (Function.update f x a)) →
      ∀ x, f (f x) = f x) ∧
    (∃ t : Tables, 0 < latticeScore t ∧
      ∀ u : Tables, changes t u ≤ 1 → latticeScore t ≤ latticeScore u) := by
  sorry

end OMA.S_mo_321799
