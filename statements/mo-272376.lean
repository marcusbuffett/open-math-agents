import Mathlib

/-!
# Lower and upper bounds for number of ideals

Source: https://mathoverflow.net/questions/272376
Credit: @marcusbuffett

For s ≥ 3, let N be the number of words in r letters of lengths 2
through s − 1. Over a field with q elements, the number of ideals
contained in the degree-at-least-two part of the truncated free
algebra is between 2^(r^(s−1)) and q^(N²). The lower bound uses all
coordinate subspaces in top degree. The upper bound counts spanning
tuples of length N. Stability under left and right letter multiplication
is equivalent to being a two-sided ideal of the ambient algebra.
-/

open scoped BigOperators

namespace OMA.S_mo_272376

abbrev Words (r s : ℕ) := {w : List (Fin r) // 2 ≤ w.length ∧ w.length < s}

def leftStep {r s : ℕ} {K : Type} [Field K] [Fintype (Words r s)]
    (a : Fin r) (x : Words r s → K) : Words r s → K := by
  classical
  exact fun w ↦ ∑ v, if w.val = a :: v.val then x v else 0

def rightStep {r s : ℕ} {K : Type} [Field K] [Fintype (Words r s)]
    (a : Fin r) (x : Words r s → K) : Words r s → K := by
  classical
  exact fun w ↦ ∑ v, if w.val = v.val ++ [a] then x v else 0

def Ideals (K : Type) [Field K] (r s : ℕ) [Fintype (Words r s)] :=
  {U : Submodule K (Words r s → K) // ∀ a x, x ∈ U → leftStep a x ∈ U ∧ rightStep a x ∈ U}

theorem main : ∀ (K : Type) [Field K] [Fintype K] (r s : ℕ), 3 ≤ s →
    ∃ inst : Fintype (Words r s),
      letI := inst
      2 ^ (r ^ (s - 1)) ≤ Nat.card (Ideals K r s) ∧
        Nat.card (Ideals K r s) ≤ Fintype.card K ^ ((Fintype.card (Words r s)) ^ 2) := by
  sorry

end OMA.S_mo_272376
