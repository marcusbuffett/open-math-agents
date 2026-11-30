import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# About the inverse function theorem in the étale topology

Source: https://mathoverflow.net/questions/414229
Credit: @marcusbuffett
-/

namespace OMA.S_mo_414229

open scoped BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The local inverse statement in the étale topology. After passing to
an étale neighborhood of the image point, an open subscheme of the
pullback through the lifted point maps isomorphically to the base. An
open-immersion section identifies precisely such an open subscheme. -/
theorem main :
    ∀ (X S : Scheme) (f : X ⟶ S) (p : X),
      (∃ U : X.Opens, p ∈ U ∧ Etale (U.ι ≫ f)) →
      ∃ (V : Scheme) (v : V ⟶ S) (q : V)
        (s : V ⟶ pullback f v),
        Etale v ∧ v q = f p ∧ IsOpenImmersion s ∧ s ≫ pullback.snd f v = 𝟙 V ∧
          (s ≫ pullback.fst f v) q = p := by
  sorry

end OMA.S_mo_414229
