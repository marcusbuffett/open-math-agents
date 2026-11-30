import Mathlib

/-! Source: https://mathoverflow.net/questions/430803 -/

namespace OMA.S_mo_430803

open scoped BigOperators Matrix

/-- Center each column, as required by least-squares regression with an intercept. -/
noncomputable def centeredDesign {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin K) ℝ :=
  fun r j => X r j - (∑ s, X s j) / N

/-- The response-independent coefficient matrix for full-rank centered least squares. -/
noncomputable def slopeMatrix {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin K) (Fin N) ℝ :=
  let Z := centeredDesign X
  (Z.transpose * Z)⁻¹ * Z.transpose

/-- A coordinate line through a point. -/
def line {K : ℕ} (x : Fin K → ℝ) (j : Fin K) (t : ℝ) : Fin K → ℝ :=
  fun l => if l = j then t else x l

/-- Each slope row admits a nonnegative unit-mass decomposition over ordered sample pairs
    that differ only in that row's feature. The condition can be checked from the design. -/
def AxisContrasts {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ) : Prop :=
  ∀ j : Fin K, ∃ (M : ℕ) (a b : Fin M → Fin N) (w : Fin M → ℝ),
    (∀ p, 0 ≤ w p) ∧ (∑ p, w p) = 1 ∧
    (∀ p, X (a p) j < X (b p) j) ∧
    (∀ p l, l ≠ j → X (a p) l = X (b p) l) ∧
    ∀ y : Fin N → ℝ, (slopeMatrix X).mulVec y j =
      ∑ p, w p * ((y (b p) - y (a p)) / (X (b p) j - X (a p) j))

/-- Compute the fitted slope for one response after centering it. -/
noncomputable def fittedSlope {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ)
    (y : Fin N → ℝ) (j : Fin K) : ℝ :=
  (slopeMatrix X).mulVec (fun r => y r - (∑ s, y s) / N) j

/-- A design whose centered least-squares rows are convex combinations of axis-parallel secant contrasts preserves every entrywise Jacobian bound. -/
theorem main : ∀ {N K L : ℕ} (X : Matrix (Fin N) (Fin K) ℝ)
    (f : (Fin K → ℝ) → (Fin L → ℝ)) (lo hi : ℝ),
    IsUnit ((centeredDesign X).transpose * centeredDesign X).det →
    AxisContrasts X →
    (∀ x j i, Differentiable ℝ (fun t => f (line x j t) i)) →
    (∀ x j i t, lo ≤ deriv (fun u => f (line x j u) i) t ∧
      deriv (fun u => f (line x j u) i) t ≤ hi) →
    ∀ i j, lo ≤ fittedSlope X (fun r => f (X r) i) j ∧
      fittedSlope X (fun r => f (X r) i) j ≤ hi := by sorry

end OMA.S_mo_430803
