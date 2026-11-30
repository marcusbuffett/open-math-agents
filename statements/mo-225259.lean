import Mathlib

/-!
# Higher tangent bundles of manifolds with non integer dimension

Source: https://mathoverflow.net/questions/225259
Credit: @marcusbuffett
-/

namespace OMA.S_mo_225259

open scoped BigOperators

open Asymptotics Filter
open scoped Topology ContDiff

/-- In local smooth coordinates, order-`k` contact of curves through the
same point identifies exactly their jets of order `⌊k⌋`. In particular an
integer order gives the usual higher tangent fiber, and a fractional order
in the same unit interval gives the same equivalence relation. -/
theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ → E) (k : ℝ), 0 ≤ k → ContDiffAt ℝ ∞ a 0 →
    ContDiffAt ℝ ∞ b 0 → a 0 = b 0 →
    (((fun t => ‖a t - b t‖) =o[𝓝 0] (fun t => |t| ^ k)) ↔
      ∀ j : ℕ, j ≤ ⌊k⌋₊ → iteratedDeriv j a 0 = iteratedDeriv j b 0) := by
  sorry

end OMA.S_mo_225259
