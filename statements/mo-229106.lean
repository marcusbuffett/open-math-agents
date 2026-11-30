import Mathlib

/-!
# Sample integer points of cross-polytope uniformly

Source: https://mathoverflow.net/questions/229106
Credit: @marcusbuffett

For a support of size k, choose k signs and a weak composition of r − k
into k + 1 parts. The extra part is slack. These data encode the lattice
points bijectively, and there are 2^k choose(r,k) codes per support.
Consequently one can sample k with weights choose(d,k) 2^k choose(r,k),
then sample the support, the signs, and the composition independently and
uniformly. Stars and bars samples the composition by drawing k bar positions
in r slots. Subset sampling or binomial unranking takes polynomial time in
d and log(r + 1) and does not require enumerating the r slots.
-/

open scoped BigOperators

namespace OMA.S_mo_229106

abbrev Ball (r d : ℕ) := {x : Fin d → ℤ // ∑ i, (x i).natAbs ≤ r}

abbrev DataFor (r : ℕ) {d : ℕ} (s : Finset (Fin d)) :=
  (s → Bool) × Sym (Option s) (r - s.card)

abbrev Codes (r d : ℕ) :=
  Σ s : {s : Finset (Fin d) // s.card ≤ r}, DataFor r s.val

theorem main : ∀ r d : ℕ, Nonempty (Codes r d ≃ Ball r d) ∧
    ∀ s : Finset (Fin d), s.card ≤ r →
      Nat.card (DataFor r s) = 2 ^ s.card * r.choose s.card := by
  sorry

end OMA.S_mo_229106
