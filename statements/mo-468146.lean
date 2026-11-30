import Mathlib

/-!
# Optimal set partition

Source: https://mathoverflow.net/questions/468146
Credit: @marcusbuffett

For additive block utility and cost, this is a zero-one set-partitioning
problem with a cardinality constraint and one budget constraint. Each
nonempty subset has one binary variable. The same objective values are
attainable under both formulations, for any block weights and budget.
-/

namespace OMA.S_mo_468146

def blocks {n : ℕ} (S : Finset (Fin n)) := S.powerset.erase ∅

abbrev Binary (n : ℕ) := Finset (Fin n) → Bool

def valid {n : ℕ} (S : Finset (Fin n)) (x : Binary n) : Prop :=
  ∀ B, x B = true → B ∈ blocks S

def weighted {n : ℕ} {R : Type} [AddCommMonoid R]
    (S : Finset (Fin n)) (x : Binary n) (w : Finset (Fin n) → R) : R :=
  ∑ B ∈ blocks S, if x B then w B else 0

theorem main : ∀ (n : ℕ) (S : Finset (Fin n)) (g : ℕ)
    (cost utility : Finset (Fin n) → ℝ) (budget value : ℝ),
    (∃ P : Finpartition S, P.parts.card = g ∧ (∑ B ∈ P.parts, cost B) ≤ budget ∧
      (∑ B ∈ P.parts, utility B) = value) ↔
    (∃ x : Binary n, valid S x ∧
      (∀ a ∈ S, weighted S x (fun B ↦ if a ∈ B then (1 : ℕ) else 0) = 1) ∧
      weighted S x (fun _ ↦ (1 : ℕ)) = g ∧
      weighted S x cost ≤ budget ∧ weighted S x utility = value) := by
  sorry

end OMA.S_mo_468146
