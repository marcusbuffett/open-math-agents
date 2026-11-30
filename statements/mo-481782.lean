import Mathlib

/-!
# Link between Carathéodory's criterion and commutation in an orthomodular lattice?

Source: https://mathoverflow.net/questions/481782
Credit: @marcusbuffett

Both notions of centrality have a direct product interpretation.
For an orthomodular lattice, a central element is exactly one for
which taking the meets with that element and its complement gives
an order isomorphism onto the two lower intervals. For an outer
measure, the analogous cut of the powerset is always a bijection,
and preserves the extended symmetric-difference distance into
the sum of the two restricted distances exactly for Carathéodory
measurable cuts.
-/

namespace OMA.S_mo_481782

open MeasureTheory

structure OrthomodularLaws (L : Type) [Lattice L] [BoundedOrder L] [Compl L] : Prop where
  antitone_compl : Antitone (compl : L → L)
  compl_compl : ∀ a : L, aᶜᶜ = a
  inf_compl : ∀ a : L, a ⊓ aᶜ = ⊥
  orthomodular : ∀ {a b : L}, a ≤ b → b = a ⊔ (b ⊓ aᶜ)

def latticeCut {L : Type} [Lattice L] [Compl L] (p a : L) :
    Set.Iic p × Set.Iic pᶜ :=
  (⟨a ⊓ p, inf_le_right⟩, ⟨a ⊓ pᶜ, inf_le_right⟩)

def setCut {X : Type} (A U : Set X) : Set.Iic A × Set.Iic Aᶜ :=
  (⟨U ∩ A, Set.inter_subset_right⟩, ⟨U ∩ Aᶜ, Set.inter_subset_right⟩)

def splitDistance {X : Type} (μ : OuterMeasure X) (A : Set X) : Prop :=
  ∀ U V : Set X, μ (symmDiff U V) =
    μ (symmDiff (U ∩ A) (V ∩ A)) + μ (symmDiff (U ∩ Aᶜ) (V ∩ Aᶜ))

theorem main :
  (∀ (L : Type) [Lattice L] [BoundedOrder L] [Compl L],
    OrthomodularLaws L → ∀ p : L,
    (∀ a : L, a = (a ⊓ p) ⊔ (a ⊓ pᶜ)) ↔
      ∃ e : L ≃o (Set.Iic p × Set.Iic pᶜ), ∀ a, e a = latticeCut p a) ∧
  (∀ (X : Type) (μ : OuterMeasure X) (A : Set X),
    Function.Bijective (setCut A) ∧
      (μ.IsCaratheodory A ↔ splitDistance μ A)) := by
  sorry

end OMA.S_mo_481782
