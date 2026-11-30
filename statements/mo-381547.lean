import Mathlib

/-!
# Isometries of fiber bundles

Source: https://mathoverflow.net/questions/381547
Credit: @marcusbuffett

For a Riemannian product, equip the product with the square-sum distance.
Among all isometries, the ones preserving the fibers in both directions
are exactly the products of a fiber isometry and a base isometry. Thus
on this group the sequence is split exact. It gives a sufficient
condition for the sequence with the full isometry group: all total-space
isometries must preserve the fibers. The factor swap on the Euclidean
plane shows why fiber preservation cannot simply be omitted.
-/

namespace OMA.S_mo_381547

open WithLp

abbrev ProductSpace (F B : Type) := WithLp 2 (F × B)

def FiberPreserving {F B : Type} [MetricSpace F] [MetricSpace B]
    (u : ProductSpace F B ≃ᵢ ProductSpace F B) : Prop :=
  ∀ p q, (u p).snd = (u q).snd ↔ p.snd = q.snd

def Splits {F B : Type} [MetricSpace F] [MetricSpace B]
    (u : ProductSpace F B ≃ᵢ ProductSpace F B)
    (ab : (F ≃ᵢ F) × (B ≃ᵢ B)) : Prop :=
  ∀ p, u p = toLp 2 (ab.1 p.fst, ab.2 p.snd)

theorem main :
    (∀ {F B : Type} [MetricSpace F] [MetricSpace B] [Nonempty F] [Nonempty B]
      (u : ProductSpace F B ≃ᵢ ProductSpace F B),
      FiberPreserving u ↔ ∃! ab, Splits u ab) ∧
    (∀ {F B : Type} [MetricSpace F] [MetricSpace B]
      (ab : (F ≃ᵢ F) × (B ≃ᵢ B)),
      ∃ u : ProductSpace F B ≃ᵢ ProductSpace F B, Splits u ab) ∧
    ∃ u : ProductSpace ℝ ℝ ≃ᵢ ProductSpace ℝ ℝ, ¬ FiberPreserving u := by
  sorry

end OMA.S_mo_381547
