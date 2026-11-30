import Mathlib

/-!
# Algebras of the cone monad on Top?

Source: https://mathoverflow.net/questions/356252
Credit: @marcusbuffett

In Top, contractibility does not suffice for an algebra of the cone
monad. Use the coefficient of the original point as the interval
parameter, so monad multiplication multiplies the parameters.
For any continuous action satisfying those laws, every open
singleton belongs to every open neighborhood of the cone point.
The five-point fence with three maximal points is contractible
but has no possible cone point with this property.
-/

namespace OMA.S_mo_356252

open Set
open scoped unitInterval

def ConeAlgebra {X : Type} [TopologicalSpace X] (p : X) : Prop :=
  ∃ h : C(I × X, X), (∀ x, h (0, x) = p) ∧ (∀ x, h (1, x) = x) ∧
    ∀ s t x, h (s, h (t, x)) = h (s * t, x)

def Fence := Fin 5 deriving Fintype, DecidableEq

instance (n : ℕ) : OfNat Fence n := ⟨(OfNat.ofNat n : Fin 5)⟩

def Above (x y : Fence) : Prop :=
  x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 3 ∧ (y = 2 ∨ y = 4))

instance : DecidableRel Above := fun x y => inferInstanceAs (Decidable
  (x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 3 ∧ (y = 2 ∨ y = 4))))

instance : TopologicalSpace Fence where
  IsOpen U := ∀ ⦃x y⦄, Above x y → x ∈ U → y ∈ U
  isOpen_univ := by simp
  isOpen_inter U V hU hV _ _ hxy hx := ⟨hU hxy hx.1, hV hxy hx.2⟩
  isOpen_sUnion S hS _ _ hxy hx := by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨U, hU, hS U hU hxy hxU⟩

theorem main :
    (∀ {X : Type} [TopologicalSpace X] (p : X), ConeAlgebra p →
      ∀ y : X, IsOpen ({y} : Set X) → ∀ U : Set X, IsOpen U → p ∈ U → y ∈ U) ∧
      ContractibleSpace Fence ∧ ¬ ∃ p : Fence, ConeAlgebra p := by
  sorry

end OMA.S_mo_356252
