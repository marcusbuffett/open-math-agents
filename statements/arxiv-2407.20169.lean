import Mathlib

namespace OMA.S_arxiv_2407_20169

open scoped Matrix

/-- The colours specify the two sides of an affine strict separator. -/
def StrictlySeparated {d n : ℕ} (K : Fin n → Set (Fin d → ℝ))
    (colour : Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∃ a : Fin d → ℝ, ∃ b : ℝ, ∀ i ∈ s, ∀ x ∈ K i,
    if colour i then a ⬝ᵥ x < b else b < a ⬝ᵥ x

def HasBothColours {n : ℕ} (colour : Fin n → Bool) : Prop :=
  (∃ i, colour i = true) ∧ (∃ i, colour i = false)

/--
Károly Bezdek and Zsolt Lángi, *On separability in discrete geometry*,
Corollary 2.9 (https://arxiv.org/abs/2407.20169).

A finite family of convex bodies is nonseparable if and only if every
partition has a subfamily of at most d+2 bodies without a strict separator
for the induced partition. The ambient space is the coordinate space R^d.
-/
theorem main : ∀ (d n : ℕ), 2 ≤ d → ∀ (K : Fin n → Set (Fin d → ℝ)),
    (∀ i, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (interior (K i)).Nonempty) →
    ((∀ colour : Fin n → Bool, HasBothColours colour →
        ¬ StrictlySeparated K colour Finset.univ) ↔
     (∀ colour : Fin n → Bool, HasBothColours colour →
        ∃ s : Finset (Fin n), s.card ≤ d + 2 ∧ ¬ StrictlySeparated K colour s)) := by sorry

end OMA.S_arxiv_2407_20169
