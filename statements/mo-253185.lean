import Mathlib

/-!
# possible degree sequences for a graph with multiple edges but no loops

Source: https://mathoverflow.net/questions/253185
Credit: @marcusbuffett

A multigraph is represented by its symmetric loopless edge multiplicities.
The characterization uses bounded upper-triangular integer variables and
a finite family of lexicographic inequalities, one per permutation.
-/

namespace OMA.S_mo_253185

open scoped BigOperators

def remainingDegree {n : ℕ} (G : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (i v : Fin n) : ℕ :=
  ∑ j : Fin n, if i ≤ j then G v (p j) else 0

def degrees {n : ℕ} (G : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    Fin n → ℕ :=
  fun i => remainingDegree G p i (p i)

def MaxDegreeOrder {n : ℕ} (G : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    Prop :=
  ∀ i j, i ≤ j → remainingDegree G p i (p j) ≤ degrees G p i

def Graphic {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ (G : Fin n → Fin n → ℕ) (p : Equiv.Perm (Fin n)),
    (∀ i j, G i j = G j i) ∧ (∀ i, G i i = 0) ∧ MaxDegreeOrder G p ∧
      degrees G p = d ∧
      ∀ q, MaxDegreeOrder G q → toLex (degrees G q) ≤ toLex d

def edgeWeight {n : ℕ} {d : Fin n → ℕ}
    (a : (i : Fin n) → (j : Fin n) → i < j → Fin (d i + 1))
    (i j : Fin n) : ℕ :=
  if h : i < j then a i j h else if h : j < i then a j i h else 0

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ), Graphic d ↔
      ∃ a : (i : Fin n) → (j : Fin n) → i < j → Fin (d i + 1),
        (∀ i, (∑ j : Fin n, if h : i < j then (a i j h : ℕ) else 0) = d i) ∧
        ∀ p : Equiv.Perm (Fin n), toLex (degrees (edgeWeight a) p) ≤ toLex d := by
  sorry

end OMA.S_mo_253185
