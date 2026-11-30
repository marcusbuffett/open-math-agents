import Mathlib

/-! Source: https://mathoverflow.net/questions/270718 -/

namespace OMA.S_mo_270718

open SemidirectProduct

section
variable {G H P Q : Type} [Group G] [Group H] [MulAction G P] [MulAction H Q]

/-- The semidirect product acts on the coinduced G-poset and the H-poset. -/
def act (φ : H →* MulAut G) (k : G ⋊[φ] H) (x : (H → P) × Q) : (H → P) × Q :=
  (fun t => φ t⁻¹ k.left • x.1 (k.right⁻¹ * t), k.right • x.2)

end

/-- Coinduction gives a functorial semidirect-product poset, with a coordinate criterion for recognizing its image. -/
theorem main : ∀ {G H : Type} [Group G] [Group H] (φ : H →* MulAut G)
    {P Q : Type} [PartialOrder P] [PartialOrder Q] [MulAction G P] [MulAction H Q],
    (∀ g : G, Monotone (fun p : P => g • p)) →
    (∀ h : H, Monotone (fun q : Q => h • q)) →
    (∀ x : (H → P) × Q, act φ 1 x = x) ∧
    (∀ k l : G ⋊[φ] H, ∀ x : (H → P) × Q, act φ (k * l) x = act φ k (act φ l x)) ∧
    (∀ k : G ⋊[φ] H, Monotone (act φ (P := P) (Q := Q) k)) ∧
    (∀ {P' Q' : Type} [PartialOrder P'] [PartialOrder Q']
      [MulAction G P'] [MulAction H Q'] (f : P →o P') (g : Q →o Q'),
      (∀ a : G, ∀ x : P, f (a • x) = a • f x) →
      (∀ b : H, ∀ y : Q, g (b • y) = b • g y) →
      ∀ k : G ⋊[φ] H, ∀ x : (H → P) × Q,
        ((fun t => f ((act φ k x).1 t)), g (act φ k x).2) =
          act φ k ((fun t => f (x.1 t)), g x.2)) ∧
    ∀ {R : Type} [PartialOrder R] [MulAction (G ⋊[φ] H) R],
      (∀ k : G ⋊[φ] H, Monotone (fun r : R => k • r)) →
      ∀ (f : R →o P) (g : R →o Q),
      (∀ a : G, ∀ r : R, f ((inl a : G ⋊[φ] H) • r) = a • f r) →
      (∀ k : G ⋊[φ] H, ∀ r : R, g (k • r) = k.right • g r) →
      ∃! F : R →o (H → P) × Q,
        (∀ k : G ⋊[φ] H, ∀ r : R, F (k • r) = act φ k (F r)) ∧
        (∀ r : R, (F r).1 1 = f r ∧ (F r).2 = g r) ∧
        ((∃ e : R ≃o (H → P) × Q, ∀ r, e r = F r) ↔
          Function.Surjective F ∧ ∀ r r' : R, F r ≤ F r' → r ≤ r') := by sorry

end OMA.S_mo_270718
