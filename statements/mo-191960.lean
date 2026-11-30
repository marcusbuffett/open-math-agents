import Mathlib

/-!
# Effects of merging states on the limiting distribution of a Markov Chain

Source: https://mathoverflow.net/questions/191960
Credit: @marcusbuffett

The rows of the transition matrix are indexed by source state.
After a merger, the deleted index is an alias of the surviving state,
including when the initial state is the deleted one. The hypotheses on
the three cost limits apply whenever all three limiting distributions exist.
-/

namespace OMA.S_mo_191960

open Filter
open scoped Topology

def step {S : Type} [Fintype S] (P : S → S → ℝ) (f : S → ℝ) (i : S) : ℝ :=
  ∑ j, P i j * f j

def after {S : Type} [Fintype S] (P : S → S → ℝ) (w : S → ℕ)
    (r : S → S) (i : S) (t : ℕ) : ℝ :=
  (step P)^[t] (fun j => (w (r j) : ℝ)) (r i)

def redirect {S : Type} [DecidableEq S] (remove keep i : S) : S :=
  if i = remove then keep else i

def merged {S : Type} [Fintype S] [DecidableEq S] (P : S → S → ℝ)
    (remove keep : S) (i j : S) : ℝ :=
  ∑ k, if redirect remove keep k = j then P (redirect remove keep i) k else 0

theorem main :
    ∀ (S : Type) [Fintype S] [DecidableEq S] (P : S → S → ℝ) (w : S → ℕ)
      (q s x : S) (a b c : ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → q ≠ s →
      Tendsto (after P w id x) atTop (𝓝 a) →
      Tendsto (after (merged P q s) w (redirect q s) x) atTop (𝓝 b) →
      Tendsto (after (merged P s q) w (redirect s q) x) atTop (𝓝 c) →
      b ≤ a ∨ c ≤ a := by
  sorry

end OMA.S_mo_191960
