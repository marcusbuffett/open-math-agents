import Mathlib

/-!
# Homeomorphism between $L^p$-spaces on metric spaces and $L^p$-spaces on Euclidean space

Source: https://mathoverflow.net/questions/334531
Credit: @marcusbuffett

Both assertions can fail for p = 1 on the real line. A pointed
homeomorphism of the target can destroy local integrability. For a
sigma-finite Borel measure with accumulating atoms, continuous functions
in the proposed space need not approximate all its elements even on one
compact set.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_334531

def LocalOne (μ : Measure ℝ) (x₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∀ K : Set ℝ, IsCompact K → IntegrableOn (fun x ↦ f x - f x₀) K μ

theorem main :
    (∃ e : ℝ ≃ₜ ℝ, e 0 = 0 ∧
      ∃ f, LocalOne volume 0 f ∧ ¬ LocalOne volume 0 (e ∘ f)) ∧
    (∃ (μ : Measure ℝ) (K : Set ℝ) (f : ℝ → ℝ),
      SigmaFinite μ ∧ IsCompact K ∧ LocalOne μ 1 f ∧
      ∀ g, Continuous g → LocalOne μ 1 g →
        ENNReal.ofReal (1 / 2) ≤ ∫⁻ x in K, ENNReal.ofReal |f x - g x| ∂μ) := by
  sorry

end OMA.S_mo_334531
