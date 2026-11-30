import Mathlib

/-!
# The k-ification of the compact-open topology for weak Hausdorff compactly generated spaces

Source: https://mathoverflow.net/questions/336116
Credit: @marcusbuffett

The topologies agree after k-ification. Weak Hausdorffness is expressed
by the equivalent condition that each continuous image of a compact
Hausdorff space has Hausdorff subspace topology.
-/

open Set
open scoped Topology

namespace OMA.S_mo_336116

abbrev hausCompactOpen (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace C(X, Y) :=
  TopologicalSpace.generateFrom {s | ∃ (K : Set X) (_ : IsCompact K) (_ : T2Space K)
    (U : Set Y), IsOpen U ∧ s = {f : C(X, Y) | MapsTo f K U}}

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X]
    (hX : ∀ (P : CompHaus.{0}) (p : C(P, X)), T2Space (range p)),
    @TopologicalSpace.compactlyGenerated.{0, 0} C(X, Y) (hausCompactOpen X Y) =
      TopologicalSpace.compactlyGenerated.{0, 0} C(X, Y) := by
  sorry

end OMA.S_mo_336116
