import Mathlib

/-!
# Minimum size of a Diophantine equation detecting the emptiness of a recursive set

Source: https://mathoverflow.net/questions/405671
Credit: @marcusbuffett

For the literal minimum size, a fixed one-bit family suffices. The two
equations are X = 0 and
1 = 0. The size bound is independent of
the program. Choosing one of these equations uniformly and computably
would decide whether a bounded-evaluation predicate ever accepts.
-/

open Nat.Partrec

namespace OMA.S_mo_405671

noncomputable def equation (b : Bool) : Polynomial ℤ :=
  if b then Polynomial.X else 1

def Solvable (b : Bool) : Prop :=
  ∃ n : ℤ, (equation b).eval n = 0

def accepts (c : Code) (n : ℤ) : Bool :=
  (c.evaln n.natAbs 0).isSome

theorem main :
    (∀ P : ℤ → Bool, ∃ b : Bool, Solvable b ↔ ∃ n, P n = true) ∧
    ¬ ∃ select : Code → Bool, Computable select ∧
      (∀ c, Solvable (select c) ↔ ∃ n, accepts c n = true) := by
  sorry

end OMA.S_mo_405671
