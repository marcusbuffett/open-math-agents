import Mathlib

/-!
# Failure of faithfully flat descent in this situation

Source: https://mathoverflow.net/questions/514164
Credit: @marcusbuffett
-/

namespace OMA.S_mo_514164

open scoped BigOperators

open Polynomial

abbrev PairRing := Polynomial (Polynomial ℂ)
abbrev TripleRing := Polynomial PairRing

/-- Pullback of the coordinate ring of the double fibre product along
a pair of coordinates on the triple fibre product. -/
noncomputable def pairMap (a b : TripleRing) : PairRing →+* TripleRing :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℂ TripleRing) b) a

/-- On the affine line over the complex point, take the trivial line bundle
and the diagonal divisor. Swapping coordinates exchanges the two chosen
sections. The unit that sends one section to the other fails the cocycle. -/
theorem main :
    let x : PairRing := X
    let y : PairRing := C X
    let a : TripleRing := X
    let b : TripleRing := C X
    let c : TripleRing := C (C X)
    let s₁ := x - y
    let s₂ := y - x
    s₁ ≠ 0 ∧ (Ideal.span ({s₁} : Set PairRing)).IsPrime ∧
    Ideal.span ({s₁} : Set PairRing) = Ideal.span ({s₂} : Set PairRing) ∧
    ∃ u : PairRingˣ, (u : PairRing) * s₁ = s₂ ∧
      pairMap a b u * pairMap b c u ≠ pairMap a c u := by
  sorry

end OMA.S_mo_514164
