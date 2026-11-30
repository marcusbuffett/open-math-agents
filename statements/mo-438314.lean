import Mathlib

/-!
# A term for a submonoid of a free abelian monoid?

Source: https://mathoverflow.net/questions/438314
Credit: @marcusbuffett
-/

namespace OMA.S_mo_438314

open scoped BigOperators

universe u v

/-- An additive monoid embeds in a free abelian monoid exactly when it has
a separating family of natural-valued additive maps whose finite partial
sums are bounded by one additive grading. The index set can have any
cardinality. -/
theorem main : ∀ (M : Type u) [AddMonoid M] (ι : Type v),
    (∃ f : M →+ (ι →₀ ℕ), Function.Injective f) ↔
    ∃ (d : M →+ ℕ) (h : ι → M →+ ℕ),
      (∀ x y : M, (∀ i, h i x = h i y) → x = y) ∧
      (∀ (x : M) (s : Finset ι), (∑ i ∈ s, h i x) ≤ d x) := by
  sorry

end OMA.S_mo_438314
