import Mathlib

/-! Source: https://mathoverflow.net/questions/457008 -/

namespace OMA.S_mo_457008

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

/-- Real Fourier coordinates for (L^2), ordered as the constant mode and pairs of modes. -/
abbrev FourierL2 := lp (fun _ : ℕ => ℝ) 2

/-- White noise with characteristic functional (e^{-\|f\|^2}) in real Fourier coordinates. -/
noncomputable def noise : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 2)

/-- Keep the constant Fourier mode and the first (N) pairs of modes. -/
noncomputable def projectFourier (N : ℕ) (x : ℕ → ℝ) : FourierL2 :=
  ∑ i ∈ Finset.range (2 * N + 1), lp.single 2 i (x i)

/-- Extend a map on square-summable sequences by zero. -/
noncomputable def extendByZero (F : FourierL2 → FourierL2) (x : ℕ → ℝ) : FourierL2 := by
  classical
  exact if h : Memℓp x 2 then F ⟨x, h⟩ else 0

/-- A bounded nonlinear map of the zeroth Fourier coefficient gives nonzero projected Gaussian expectations even though its extension by zero has zero expectation. -/
theorem main : ∃ F : FourierL2 → FourierL2,
    (∀ x, ‖F x‖ ≤ ‖x‖) ∧
    (∀ N, Integrable (fun x => F (projectFourier N x)) noise) ∧
    (∫ x, extendByZero F x ∂noise) = 0 ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ N, (∫ x, F (projectFourier N x) ∂noise) 0 = c := by sorry

end OMA.S_mo_457008
