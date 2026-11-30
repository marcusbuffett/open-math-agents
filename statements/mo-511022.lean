import Mathlib

/-!
# Induced functor on categories of modules

Source: https://mathoverflow.net/questions/511022
Credit: @marcusbuffett

The lifting claim for a bare natural tensor equivalence already fails
in the symmetric monoidal category of real vector spaces, regarded as
an infinity category via its nerve. Use the identity as the lax
monoidal functor and the algebra objects real times real and complex.
The left-tensor functors on real vector spaces are naturally isomorphic.
There is no lift of the identity to these module categories, even
allowing the square of underlying-vector-space functors to commute
up to natural isomorphism.
-/

namespace OMA.S_mo_511022

open CategoryTheory MonoidalCategory

noncomputable abbrev restrictProd : ModuleCat.{0} (ℝ × ℝ) ⥤ ModuleCat.{0} ℝ :=
  ModuleCat.restrictScalars (algebraMap ℝ (ℝ × ℝ))

noncomputable abbrev restrictComplex : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℝ :=
  ModuleCat.restrictScalars (algebraMap ℝ ℂ)

theorem main :
  Nonempty (tensorLeft (ModuleCat.of ℝ ℂ) ≅ tensorLeft (ModuleCat.of ℝ (ℝ × ℝ))) ∧
    ¬ ∃ F : ModuleCat.{0} (ℝ × ℝ) ⥤ ModuleCat.{0} ℂ,
      Nonempty (F ⋙ restrictComplex ≅ restrictProd) := by
  sorry

end OMA.S_mo_511022
