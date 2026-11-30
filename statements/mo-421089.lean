import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Order.Closure

/-!
# Is there something similar to Lawvere-Tierney topologies for Abelian categories?

Source: https://mathoverflow.net/questions/421089
Credit: @marcusbuffett
-/

namespace OMA.S_mo_421089


open CategoryTheory CategoryTheory.Limits

/-- A site-free analogue of a local operator is a universal closure
operator on subobjects: an extensive, monotone, idempotent closure that
commutes with inverse images. In an abelian category it is controlled
by the closures of zero, which give hereditary torsion subobjects.
A subobject is dense precisely when its quotient is entirely torsion. -/
theorem main :
    ∀ (C : Type*) [Category C] [Abelian C]
      (c : ∀ X : C, ClosureOperator (Subobject X)),
      (∀ {X Y : C} (f : X ⟶ Y) (P : Subobject Y),
        c X ((Subobject.pullback f).obj P) = (Subobject.pullback f).obj (c Y P)) →
      (∀ {X Y : C} (f : X ⟶ Y) [Mono f],
        c X ⊥ = (Subobject.pullback f).obj (c Y ⊥)) ∧
      ∀ (X : C) (P : Subobject X),
        let Q := cokernel P.arrow
        let q := cokernel.π P.arrow
        c X P = (Subobject.pullback q).obj (c Q ⊥) ∧
          (c X P = ⊤ ↔ c Q ⊥ = ⊤) := by
  sorry

end OMA.S_mo_421089
