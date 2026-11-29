import Mathlib

namespace OMA.S_arxiv_2509_16868

/--
Matthew Harper, Ben-Michael Kohli, Jiebo Song, and Guillaume Tahar,
*On some log-concavity properties of the Alexander-Conway and Links-Gould
invariants*, Corollary 3.4 (https://arxiv.org/abs/2509.16868).

A nonnegative log-concave sequence indexed by the integers with no internal
zeros satisfies the log-concavity inequality at every symmetric offset.
-/
theorem main : ∀ a : ℤ → ℝ,
    (∀ i, 0 ≤ a i) →
    (∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) →
    (∀ l m r : ℤ, l ≤ m → m ≤ r → 0 < a l → 0 < a r → 0 < a m) →
    ∀ i k : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by sorry

end OMA.S_arxiv_2509_16868
