import Mathlib

/-!
# Incidence relations of subspaces with infinite descending flags

Source: https://mathoverflow.net/questions/374817
Credit: @marcusbuffett

For the product of a sequence of vector spaces, full subspaces are those
surjecting onto every finite initial segment. The orbits under linear
automorphisms preserving the descending tail flag are classified by the
filtered linear isomorphism types of the full subspaces, with filtration
given by intersecting with the ambient tails.
-/

namespace OMA.S_mo_374817

variable {K : Type*} [Field K] {V : ℕ → Type*}
variable [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

def SamePrefix (n : ℕ) (x y : ∀ i, V i) : Prop :=
  ∀ i < n, x i = y i

def Full (S : Submodule K (∀ i, V i)) : Prop :=
  ∀ n x, ∃ s : S, SamePrefix n (s : ∀ i, V i) x

def Filtered (S T : Submodule K (∀ i, V i)) : Prop :=
  ∃ e : S ≃ₗ[K] T, ∀ n (s t : S),
    SamePrefix n (s : ∀ i, V i) t ↔ SamePrefix n (e s : ∀ i, V i) (e t)

def Conjugate (S T : Submodule K (∀ i, V i)) : Prop :=
  ∃ e : (∀ i, V i) ≃ₗ[K] (∀ i, V i),
    (∀ n x y, SamePrefix n x y ↔ SamePrefix n (e x) (e y)) ∧
    (∀ x, x ∈ S ↔ e x ∈ T)

theorem main :
  ∀ {K : Type} [Field K] {V : ℕ → Type}
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    (S T : Submodule K (∀ i, V i)), Full S → Full T →
    (Conjugate S T ↔ Filtered S T) := by
  sorry

end OMA.S_mo_374817
