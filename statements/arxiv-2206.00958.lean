import Mathlib

namespace OMA.S_arxiv_2206_00958

def biprojectiveCoordinate {L : Type} [Field L] (q : ℕ) (a b c d : L) (z : L × L) : L :=
  a * z.1 ^ (q + 1) + b * z.1 ^ q * z.2 + c * z.1 * z.2 ^ q + d * z.2 ^ (q + 1)

def IsAPN {L : Type} [Field L] (F : L × L → L × L) : Prop :=
  ∀ a : L × L, a ≠ 0 → ∀ b : L × L,
    Nat.card {z : L × L // F (z + a) - F z = b} ≤ 2

/--
Faruk Göloğlu, *Classification of (q,q)-biprojective APN functions*,
Proposition 5.1 (https://arxiv.org/abs/2206.00958).

If q = 2^k and gcd(k,l) > 1, no (q,q)-biprojective map on
the square of the field of order 2^l is almost perfect nonlinear.
-/
theorem main : ∀ (L : Type) [Field L] [Fintype L] [CharP L 2] (k l : ℕ),
    0 < k → k < l → Fintype.card L = 2 ^ l → 1 < k.gcd l →
    ∀ a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : L,
      ¬ IsAPN (fun z => (biprojectiveCoordinate (2 ^ k) a₀ b₀ c₀ d₀ z,
                        biprojectiveCoordinate (2 ^ k) a₁ b₁ c₁ d₁ z)) := by sorry

end OMA.S_arxiv_2206_00958
