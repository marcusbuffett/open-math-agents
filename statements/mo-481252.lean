import Mathlib

/-!
# Is there a concept of a map of Grothendieck sites having dense image?

Source: https://mathoverflow.net/questions/481252
Credit: @marcusbuffett

The proposed test with nonempty étale schemes detects exactly dense
image on the underlying Zariski spaces. Étale maps have open image,
and a fiber product is nonempty precisely when the images meet.
For general sites, a separate categorical condition is cover density:
every object is covered by arrows from the image. Together with local
fullness it makes restriction fully faithful on the morphisms of
sheaves, the categorical analogue described in the question.
-/

namespace OMA.S_mo_481252

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

theorem main :
  (∀ (X Y : Scheme) (f : X ⟶ Y), DenseRange f ↔
      ∀ (U : Scheme) (g : U ⟶ Y) [Etale g], Nonempty U → Nonempty ↑(pullback f g)) ∧
  (∀ (C D A : Type) [Category C] [Category D] [Category A]
      (K : GrothendieckTopology D) (G : C ⥤ D)
      [G.IsCoverDense K] [G.IsLocallyFull K] (P Q : Dᵒᵖ ⥤ A)
      (_ : Presheaf.IsSheaf K Q),
      Function.Bijective (((Functor.whiskeringLeft _ _ A).obj G.op).map : (P ⟶ Q) → _)) := by
  sorry

end OMA.S_mo_481252
