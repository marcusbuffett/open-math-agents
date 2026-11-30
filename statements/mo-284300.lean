import Mathlib

/-!
# Bounds on k-tuple points for intersections of hyperplanes

Source: https://mathoverflow.net/questions/284300
Credit: @marcusbuffett

Over a finite field, count ordered pairs of distinct incident hyperplanes.
Each pair meets in at most as many points as projective space of dimension
n minus two. The inequality includes all multiplicities at least n.
-/

namespace OMA.S_mo_284300

open scoped BigOperators LinearAlgebra.Projectivization

noncomputable def incidentCount {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (H : Fin d → Submodule K V) (P : ℙ K V) : ℕ :=
  open Classical in (Finset.univ.filter fun i => P.submodule ≤ H i).card

theorem main :
    ∀ (K V : Type) [Field K] [Finite K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (n d : ℕ), Module.finrank K V = n + 1 → 2 ≤ n →
      ∀ (H : Fin d → Submodule K V), Function.Injective H →
        (∀ i, Module.finrank K (H i) = n) →
        (∑ k ∈ Finset.Icc n d, k * (k - 1) *
          Nat.card {P : ℙ K V // incidentCount H P = k}) ≤
          d * (d - 1) * (∑ j ∈ Finset.range (n - 1), Nat.card K ^ j) := by
  sorry

end OMA.S_mo_284300
