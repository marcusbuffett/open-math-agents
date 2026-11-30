import Mathlib

/-!
# Making the analogy of finiteness and compactness precise

Source: https://mathoverflow.net/questions/450121
Credit: @marcusbuffett

Use a classifier with a distinguished true point. A family of arrows into
the classifier covers when each point of the object is sent to true by
some arrow in the family. Requiring a finite subcover is a single
categorical condition. It gives finiteness in Set with the two-element
classifier, and topological compactness in Top with the Sierpiński classifier.
-/

open CategoryTheory Set

namespace OMA.S_mo_450121
universe u v

def CoverCompact {C : Type u} [Category.{v} C] {P Ω : C} (yes : P ⟶ Ω) (X : C) : Prop :=
  ∀ (ι : Type v) (f : ι → (X ⟶ Ω)),
    (∀ x : P ⟶ X, ∃ i, x ≫ f i = yes) →
      ∃ s : Finset ι, ∀ x : P ⟶ X, ∃ i ∈ s, x ≫ f i = yes

def yesSet : PUnit.{1} ⟶ Prop := TypeCat.ofHom (fun _ ↦ True)

def sierpinski : TopCat.{0} :=
  TopCat.of Prop

def yesTop : TopCat.of PUnit.{1} ⟶ sierpinski :=
  TopCat.ofHom ⟨fun _ ↦ True, continuous_const⟩

theorem main :
    (∀ X : Type, CoverCompact yesSet X ↔ Finite X) ∧
    (∀ X : TopCat.{0}, CoverCompact yesTop X ↔ IsCompact (univ : Set X)) := by
  sorry

end OMA.S_mo_450121
