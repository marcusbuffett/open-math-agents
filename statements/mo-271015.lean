import Mathlib

/-!
# Relation between pseudo-dimension and Rademacher complexity

Source: https://mathoverflow.net/questions/271015
Credit: @marcusbuffett

The empirical binary VC bound in the question transfers to classes
valued in [0,1], with the same constant. Pseudo-shattering uses a
potentially different threshold at each point of a finite set.
-/

namespace OMA.S_mo_271015

def BoolVal (b : Bool) : ℝ := if b then 1 else 0

def Shatters {α : Type} [DecidableEq α] (G : Set (α → Bool)) (s : Finset α) : Prop :=
  ∀ a : Finset α, a ⊆ s → ∃ g ∈ G, ∀ x ∈ s, g x = decide (x ∈ a)

def PseudoShatters {α : Type} [DecidableEq α] (F : Set (α → ℝ))
    (s : Finset α) (threshold : α → ℝ) : Prop :=
  ∀ a : Finset α, a ⊆ s → ∃ f ∈ F, ∀ x ∈ s, (threshold x ≤ f x ↔ x ∈ a)

def score {α : Type} {m : ℕ} (x : Fin m → α) (ε : Fin m → Bool) (f : α → ℝ) : ℝ :=
  ∑ i, (if ε i then 1 else -1) * f (x i)

noncomputable def best {α : Type} {m : ℕ}
    (x : Fin m → α) (ε : Fin m → Bool) (F : Set (α → ℝ)) : ℝ :=
  sSup (score x ε '' F)

noncomputable def rad {α : Type} {m : ℕ} (x : Fin m → α) (F : Set (α → ℝ)) : ℝ :=
  (∑ ε, best x ε F) / ((2 : ℝ) ^ m * m)

theorem main :
    ∀ (α : Type) [DecidableEq α] (m d : ℕ), 0 < m → ∀ (x : Fin m → α) (C : ℝ),
      (∀ G : Set (α → Bool), G.Nonempty →
        (∀ s, Shatters G s → s.card ≤ d) →
        rad x ((fun g a => BoolVal (g a)) '' G) ≤ C * Real.sqrt ((d : ℝ) / m)) →
      ∀ F : Set (α → ℝ), F.Nonempty → (∀ f ∈ F, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) →
        (∀ s t, PseudoShatters F s t → s.card ≤ d) →
        rad x F ≤ C * Real.sqrt ((d : ℝ) / m) := by
  sorry

end OMA.S_mo_271015
