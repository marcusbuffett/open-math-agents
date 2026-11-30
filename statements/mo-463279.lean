import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.PUnit

/-!
# What can be said about the free-forgetful adjunction of monad algebras with respect to topoi?

Source: https://mathoverflow.net/questions/463279
Credit: @marcusbuffett
-/

namespace OMA.S_mo_463279


open CategoryTheory CategoryTheory.MonoidalCategory

/-- The monoid with an identity and an absorbing element. -/
abbrev M := WithZero (PUnit : Type)

/-- A map out of the regular left action is equivariant if it commutes
with all left translations. -/
def Equivariant {Ω : Type} [MulAction M Ω] (f : M → Ω) : Prop :=
  ∀ a b : M, f (a * b) = a • f b

/-- For the writer monad M × - on Set, the right adjoint exists. The free
action on a singleton is the regular action, which is nonterminal.
The forgetful functor cannot preserve the subobject classifier either:
even classification of subobjects of the regular action requires more
than two underlying points in the classifier. -/
theorem main :
    (tensorLeft (M : Type)).IsLeftAdjoint ∧
    (∃ f g : M → M, Equivariant f ∧ Equivariant g ∧ f ≠ g) ∧
    ∀ (Ω : Type) [MulAction M Ω] (truth : Ω),
      (∀ S : Set M, (∀ a : M, ∀ b ∈ S, a * b ∈ S) →
        ∃ f : M → Ω, Equivariant f ∧ ∀ b, f b = truth ↔ b ∈ S) →
      ¬ Nonempty (Ω ≃ Bool) := by
  sorry

end OMA.S_mo_463279
