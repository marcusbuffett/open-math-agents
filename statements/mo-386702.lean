import Mathlib

/-!
# 'The' object of composable triples in an internal category

Source: https://mathoverflow.net/questions/386702
Credit: @marcusbuffett

Associativity of composition for an internal category can be checked on
generalized composable triples. This condition is equivalent to the
single associativity equation on either of the two iterated pullbacks
of the source and target maps. Each choice supplies both composites
without requiring an isomorphism between the two pullbacks in the equation.
The identity map and unit laws play no role in this equivalence.
-/

namespace OMA.S_mo_386702

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [HasPullbacks C]
variable {A O : C} {src tgt : A ⟶ O}

noncomputable def multiply (m : pullback tgt src ⟶ A) {X : C}
    (a b : X ⟶ A) (h : a ≫ tgt = b ≫ src) : X ⟶ A :=
  pullback.lift a b h ≫ m

structure Triple (src tgt : A ⟶ O) (X : C) where
  first : X ⟶ A
  second : X ⟶ A
  third : X ⟶ A
  first_second : first ≫ tgt = second ≫ src
  second_third : second ≫ tgt = third ≫ src

def AssocOn (m : pullback tgt src ⟶ A)
    (hs : m ≫ src = pullback.fst tgt src ≫ src)
    (ht : m ≫ tgt = pullback.snd tgt src ≫ tgt)
    {X : C} (t : Triple src tgt X) : Prop :=
  multiply m (multiply m t.first t.second t.first_second) t.third
    (by simp only [multiply, Category.assoc, ht, pullback.lift_snd_assoc,
      t.second_third]) =
  multiply m t.first (multiply m t.second t.third t.second_third)
    (by simp only [multiply, Category.assoc, hs, pullback.lift_fst_assoc,
      t.first_second])

noncomputable def leftTriple (src tgt : A ⟶ O) :
    Triple src tgt (pullback (pullback.snd tgt src ≫ tgt) src) where
  first := pullback.fst _ _ ≫ pullback.fst tgt src
  second := pullback.fst _ _ ≫ pullback.snd tgt src
  third := pullback.snd _ _
  first_second := by simp only [Category.assoc, pullback.condition]
  second_third := by rw [Category.assoc, pullback.condition]

noncomputable def rightTriple (src tgt : A ⟶ O) :
    Triple src tgt (pullback tgt (pullback.fst tgt src ≫ src)) where
  first := pullback.fst _ _
  second := pullback.snd _ _ ≫ pullback.fst tgt src
  third := pullback.snd _ _ ≫ pullback.snd tgt src
  first_second := by rw [Category.assoc, pullback.condition]
  second_third := by simp only [Category.assoc, pullback.condition]

theorem main :
  ∀ {C : Type} [Category C] [HasPullbacks C] {A O : C}
    (src tgt : A ⟶ O) (m : pullback tgt src ⟶ A)
    (hs : m ≫ src = pullback.fst tgt src ≫ src)
    (ht : m ≫ tgt = pullback.snd tgt src ≫ tgt),
    ((∀ (X : C) (t : Triple src tgt X), AssocOn m hs ht t) ↔
      AssocOn m hs ht (leftTriple src tgt)) ∧
    ((∀ (X : C) (t : Triple src tgt X), AssocOn m hs ht t) ↔
      AssocOn m hs ht (rightTriple src tgt)) := by
  sorry

end OMA.S_mo_386702
