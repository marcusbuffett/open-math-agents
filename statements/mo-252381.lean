import Mathlib

/-!
# Is the Itō integral $\int_0^TΦ_t\:{\rm d}B_t$ the mean-square limit of $\sum_{i=1}^nΦ_{t_{i-1}}(B_{t_i}-B_{t_{i-1}})$ as $\max_i(t_i-t_{i-1})\to 0$?

Source: https://mathoverflow.net/questions/252381
Credit: @marcusbuffett

Use a deterministic Borel time function as the progressively measurable integrand
on any filtered probability space. It represents zero in product-space L², so
its Itō integral is zero by the isometry. Along uniform partitions the squared
time L² error stays equal to T, and the stochastic sums are the full endpoint
increment, whose squared L² norm for Brownian motion is T.
-/

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_252381

noncomputable def grid (T : ℝ) (n i : ℕ) : ℝ := T * i / (n + 1)

theorem main : ∀ T : ℝ, 0 < T →
    ∃ φ : ℝ → ℝ, Measurable φ ∧ φ =ᵐ[volume] 0 ∧
      Tendsto (fun n : ℕ ↦ T / (n + 1 : ℝ)) atTop (𝓝 0) ∧
      (∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
        ∫ t in grid T n i..grid T n (i + 1), (φ (grid T n i) - φ t) ^ 2) = T) ∧
      (∀ (Ω : Type) (B : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω),
        (∑ i ∈ Finset.range (n + 1), φ (grid T n i) *
          (B (grid T n (i + 1)) ω - B (grid T n i) ω)) = B T ω - B 0 ω) := by
  sorry

end OMA.S_mo_252381
