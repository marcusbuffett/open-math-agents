import Mathlib

/-!
# Combinatorics question

Source: https://mathoverflow.net/questions/320771
Credit: @marcusbuffett

There is a counterexample with three chosen rows, in dimension seven.
Indices are shifted to start at zero. At the full prefix the ordering
test against indices outside that prefix is vacuous, so the prefix has
maximum length and no further stage of the ordering rule is needed.
-/

namespace OMA.S_mo_320771

theorem main :
    ∃ (A : Matrix (Fin 7) (Fin 7) ℝ) (α : Fin 3 → Fin 7),
      A.det ≠ 0 ∧ A 0 0 = 1 ∧
      (∀ i j, j < i → A i j = 0) ∧
      α 0 = 0 ∧ Function.Injective α ∧
      (∀ j i : Fin 2, 3 ≤ i.val →
        Nat.dist (α j.castSucc).val (α j.succ).val <
          Nat.dist (α i.castSucc).val (α i.succ).val) ∧
      (∀ t : Fin 7, t ≠ 0 → ∃ i : Fin 3, ∀ j : Fin 3, α i + t ≠ α j) ∧
      ∀ s : Fin 7, (A.submatrix (fun i => α i + s)
        (Fin.castLE (by decide) : Fin 3 → Fin 7)).det = 0 := by
  sorry

end OMA.S_mo_320771
