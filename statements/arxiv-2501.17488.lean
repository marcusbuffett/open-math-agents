import Mathlib

namespace OMA.S_arxiv_2501_17488

open scoped InnerProductSpace

/--
Lesi Chen, Chengchang Liu, Luo Luo, and Jingzhao Zhang, *Faster Newton Methods
for Convex and Nonconvex Optimization in Gradient Complexity*, Proposition C.1
(https://arxiv.org/abs/2501.17488).

On a convex compact set, the implicit update (23) with the given gradient
hint is claimed to be equivalent to the explicit quadratic update (24).
The extrapolated displacement is half the difference between consecutive
increments. The Hessian is the Fréchet derivative of the gradient.
-/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (f : E → ℝ) (z zlag y v prev next : E) (η : ℝ),
    Convex ℝ X → IsCompact X → ContDiff ℝ 2 f → 0 < η → next ∈ X →
    y - z = (1 / 2 : ℝ) • (next - prev) →
    let g := gradient f z
    let H := fderiv ℝ (gradient f) zlag
    let h := g + H (y - z)
    (IsMinOn (fun x => ⟪h, x⟫_ℝ + (1 / (2 * η)) * ‖x - v‖ ^ 2) X next ↔
     IsMinOn (fun x => ⟪g, x⟫_ℝ + (1 / 4) * ⟪H (x - prev), x - prev⟫_ℝ +
       (1 / (2 * η)) * ‖x - v‖ ^ 2) X next) := by sorry

end OMA.S_arxiv_2501_17488
