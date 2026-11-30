import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/380203 -/

namespace OMA.S_mo_380203

/-- Commute one raising operator through a word of lowering operators. Each term records
its scalar coefficient and the lowering word after deleting the matching letter. -/
def commute {ι K : Type*} [DecidableEq ι] [Ring K] (a : ι → ι → K) (highest : ι → K)
    (i : ι) : List ι → List (K × List ι)
  | [] => []
  | j :: w =>
    ((commute a highest i w).map fun t => (t.1, j :: t.2)) ++
      (if i = j then [(highest i - (w.map (a i)).sum, w)] else [])

/-- Compute the scalar by processing the raising word from right to left. -/
def coefficient {ι K : Type*} [DecidableEq ι] [Ring K] (a : ι → ι → K) (highest : ι → K) :
    List ι → List ι → K
  | [], w => if w = [] then 1 else 0
  | i :: u, w =>
    ((commute a highest i w).map fun t => t.1 * coefficient a highest u t.2).sum

/-- Composition in the written order of a word of operators. -/
def word {ι K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (F : ι → V →ₗ[K] V) : List ι → V →ₗ[K] V
  | [] => LinearMap.id
  | i :: w => (F i).comp (word F w)

/-- The Chevalley commutation relations give a recursive formula for the scalar
obtained by applying a balanced raising/lowering word to a highest-weight vector.
Equal word lengths already suffice for the formula, with zero scalar possible. -/
theorem main :
    ∀ (ι K V : Type*) [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
      (a : ι → ι → K) (highest : ι → K) (E F H : ι → V →ₗ[K] V) (v : V),
      (∀ i, E i v = 0) →
      (∀ i, H i v = highest i • v) →
      (∀ i j z, E i (F j z) = F j (E i z) + if i = j then H i z else 0) →
      (∀ i j z, H i (F j z) = F j (H i z) - a i j • F j z) →
      ∀ u w : List ι, u.length = w.length →
        word E u (word F w v) = coefficient a highest u.reverse w • v := by sorry

end OMA.S_mo_380203
