import Mathlib

/-!
# Noetherian affine schemes for which localization computes the values of the structure sheaf

Source: https://mathoverflow.net/questions/331379
Credit: @marcusbuffett
-/

namespace OMA.S_mo_331379

open scoped BigOperators

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Set

/-- Elements of the base ring that vanish at no point of the chosen open. -/
def nonvanishing {R : Type*} [CommRing R] (U : Opens (PrimeSpectrum R)) : Submonoid R where
  carrier := {f | U ≤ PrimeSpectrum.basicOpen f}
  one_mem' := by
    change U ≤ PrimeSpectrum.basicOpen (1 : R)
    rw [PrimeSpectrum.basicOpen_one]
    exact le_top
  mul_mem' := by
    intro f g hf hg
    change U ≤ PrimeSpectrum.basicOpen (f * g)
    rw [PrimeSpectrum.basicOpen_mul]
    exact le_inf hf hg

/-- It suffices that every radical of an ideal is the radical of a
principal ideal. In particular the localization description holds for
every open of the spectrum of a principal ideal ring. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
      ((∀ I : Ideal R, ∃ f : R, I.radical = (Ideal.span {f}).radical) ∨
        IsPrincipalIdealRing R) →
      ∀ U : Opens (PrimeSpectrum R),
        letI : Algebra R ((Spec.structureSheaf R).obj.obj (op U)) :=
          AlgebraicGeometry.StructureSheaf.openAlgebra R (op U)
        IsLocalization (nonvanishing U) ((Spec.structureSheaf R).obj.obj (op U)) := by
  sorry

end OMA.S_mo_331379
