import Mathlib

/-!
# Modeling free Lie algebras with matrix algebras

Source: https://mathoverflow.net/questions/34936
Credit: @marcusbuffett

Index the rows and columns by words of length at most d on the generator
alphabet. Each generator acts by prepending its letter, with overflow
sent to zero. Multiplication concatenates words, and the matrices of
words of length at most d are linearly independent. Thus every relation
between noncommutative expressions of degree at most d, including
linear combinations of iterated commutators, can be tested in these matrices.
-/

namespace OMA.S_mo_34936

def Words (A : Type) (d : ℕ) := {w : List A // w.length ≤ d}

noncomputable def shift {A : Type} {d : ℕ} (a : List A) :
    Matrix (Words A d) (Words A d) ℂ := by
  classical
  exact fun u v ↦ if u.val = a ++ v.val then 1 else 0

theorem main : ∀ (A : Type) [Finite A] (d : ℕ),
    ∃ inst : Fintype (Words A d),
      letI := inst
      (∀ a b : List A, (shift a : Matrix (Words A d) (Words A d) ℂ) * shift b = shift (a ++ b)) ∧
      LinearIndependent ℂ (fun a : Words A d ↦ (shift a.val : Matrix (Words A d) (Words A d) ℂ)) := by
  sorry

end OMA.S_mo_34936
