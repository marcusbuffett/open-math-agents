import Mathlib

namespace OMA.S_arxiv_2603_08378

open scoped BigOperators ENNReal

noncomputable def gauss (x : ℝ) : ℝ := Int.fract (1 / x)

noncomputable def periodOne (a : ℕ) : ℝ :=
  (Real.sqrt ((a : ℝ) ^ 2 + 4) - a) / 2

noncomputable def orbitWeight (x : ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Finset.range j, gauss^[l] x

noncomputable def term (σ x : ℝ) (j : ℕ) : ℝ :=
  orbitWeight x j * (gauss^[j] x) ^ (-(1 / σ))

noncomputable def brjuno (σ x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (term σ x j)

/--
Ayreena Bakhtawar, Carlo Carminati, and Stefano Marmi,
*On the minimum of σ-Brjuno functions*, Proposition 4.3
(https://arxiv.org/abs/2603.08378).

At the period-one point [0; n+1], the σ-Brjuno value equals
its partial sum through K divided by one minus the product of
the first K+1 iterates, for every K.
-/
theorem main : ∀ (n : ℕ) (σ : ℝ), 0 < σ → ∀ K : ℕ,
    let x := periodOne (n + 1)
    brjuno σ x = ENNReal.ofReal
      ((∑ j ∈ Finset.range (K + 1), term σ x j) / (1 - orbitWeight x (K + 1))) := by sorry

end OMA.S_arxiv_2603_08378
