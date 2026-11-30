import Mathlib

/-!
# Maximal lengths of proper retraction chains of limit groups

Source: https://mathoverflow.net/questions/448440
Credit: @marcusbuffett

A proper retract has strictly smaller maximal proper-retraction chain
length than its ambient limit group, whenever the two maxima exist.
A chain is measured by its number of proper retractions. Every group in
the chain is a retract of the initial limit group and hence a limit group.
-/

namespace OMA.S_mo_448440

def IsLimitGroup (G : Type) [Group G] : Prop :=
  Group.FG G ∧ ∀ S : Finset G, ∃ (n : ℕ) (f : G →* FreeGroup (Fin n)), Set.InjOn f ↑S

def HasChain : ℕ → (G : Type) → [Group G] → Prop
  | 0, _, _ => True
  | n + 1, G, _ =>
    ∃ H : Subgroup G, H ≠ ⊤ ∧
      (∃ r : G →* H, Function.LeftInverse r H.subtype) ∧ HasChain n H

theorem main :
    ∀ (G : Type) [Group G], IsLimitGroup G →
      ∀ (H : Subgroup G), H ≠ ⊤ → (∃ r : G →* H, Function.LeftInverse r H.subtype) →
      ∀ kG kH : ℕ, IsGreatest {n | HasChain n G} kG →
        IsGreatest {n | HasChain n H} kH → kH < kG := by
  sorry

end OMA.S_mo_448440
