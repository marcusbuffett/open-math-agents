import Mathlib

/-!
# Estimate word-metric length in free nilpotent groups

Source: https://mathoverflow.net/questions/404051
Credit: @marcusbuffett

For the integral Heisenberg group, write (x,y,z) for the entries in
positions (1,2), (2,3), (1,3) of a unitriangular matrix. Words use the
two specified generators and their inverses. Every representing word
has length at least |x| + |y| and its length squared is at least |z|.
A word of length at most |x| + |y| + 8 (sqrt(|z|) + 1) always exists,
where the square root is rounded down.
-/

namespace OMA.S_mo_404051

inductive Letter
  | east | west | north | south
  deriving DecidableEq

def mul (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2 + a.1 * b.2.1)

def coord : Letter → ℤ × ℤ × ℤ
  | .east => (1, 0, 0)
  | .west => (-1, 0, 0)
  | .north => (0, 1, 0)
  | .south => (0, -1, 0)

def eval : List Letter → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | u :: w => mul (coord u) (eval w)

theorem main : ∀ (x y z : ℤ),
    (∀ w, eval w = (x, y, z) → x.natAbs + y.natAbs ≤ w.length ∧
      z.natAbs ≤ w.length ^ 2) ∧
    ∃ w, eval w = (x, y, z) ∧
      w.length ≤ x.natAbs + y.natAbs + 8 * (Nat.sqrt z.natAbs + 1) := by
  sorry

end OMA.S_mo_404051
