import Mathlib

/-!
# Analytic spread of an ideal after reduction

Source: https://mathoverflow.net/questions/281949
Credit: @marcusbuffett
-/

namespace OMA.S_mo_281949

open scoped BigOperators

open Polynomial

/-- The fibre cone is the Rees algebra modulo the extended residue ideal. -/
abbrev fiberCone {R : Type*} [CommRing R] (m I : Ideal R) :=
  reesAlgebra I ⧸ m.map (algebraMap R (reesAlgebra I))

def ringQuotient {R : Type*} [CommRing R] (x : R) :=
  Ideal.Quotient.mk (Ideal.span ({x} : Set R))

/-- Reduction modulo the element gives a quotient of fibre cones, so
the analytic spread can only decrease. The image of the maximal ideal
is used in the quotient, also allowing the quotient to be the zero ring. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (x : R) (_ : x ∉ I),
    let m := IsLocalRing.maximalIdeal R
    let q := ringQuotient x
    (∃ f : fiberCone m I →+* fiberCone (m.map q) (I.map q), Function.Surjective f) ∧
    ringKrullDim (fiberCone (m.map q) (I.map q)) ≤ ringKrullDim (fiberCone m I) := by
  sorry

end OMA.S_mo_281949
