import Mathlib

/-! Source: https://mathoverflow.net/questions/429513 -/

namespace OMA.S_mo_429513

open ContinuousMap

/-- The wedge of two spaces at the specified points, with the quotient topology. -/
abbrev Wedge (A B : Type) (a : A) (b : B) :=
  Quot (fun x y : A ⊕ B => x = Sum.inl a ∧ y = Sum.inr b)

/-- A space dominates another when their composite on the latter is homotopic to the identity. -/
def Dominates (X A : Type) [TopologicalSpace X] [TopologicalSpace A] : Prop :=
  ∃ (f : C(X, A)) (g : C(A, X)), (f.comp g).Homotopic (ContinuousMap.id A)

/-- There is a disconnected space for which homotopy domination is equivalent to splitting as a product or a wedge. -/
theorem main : ∃ (X : Type) (tX : TopologicalSpace X),
    ¬ @PreconnectedSpace X tX ∧
    ∀ (A : Type) (_tA : TopologicalSpace A),
      Dominates X A ↔
        (∃ (B : Type) (_ : TopologicalSpace B), Nonempty (HomotopyEquiv X (A × B))) ∨
        (∃ (B : Type) (_ : TopologicalSpace B) (a : A) (b : B),
          Nonempty (HomotopyEquiv X (Wedge A B a b))) := by sorry

end OMA.S_mo_429513
