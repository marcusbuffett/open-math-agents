import Mathlib

/-!
# Character and exponential sums over primes under GRH

Source: https://mathoverflow.net/questions/504287
Credit: @marcusbuffett

The translated mean-square bound fails for the nonprincipal character
modulo three and the center 1/3. At that center the imaginary
parts for the two nonzero residue classes have the same positive
sign. They retain a fixed fraction of their size in a window
of width proportional to 1/N. The lower bound is expressed
using the Chebyshev theta function, so it grows linearly in N
by the Chebyshev lower estimate, while the proposed bound
with delta = 1/N is constant apart from logarithms.
-/

namespace OMA.S_mo_504287

open scoped BigOperators
open Filter MeasureTheory

noncomputable def signThree (a : ZMod 3) : ℝ :=
  if a = 0 then 0 else if a = 1 then 1 else -1

noncomputable def exponentialSum (N : ℕ) (b : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (ArithmeticFunction.vonMangoldt n * signThree (n : ZMod 3) : ℝ) *
      Complex.exp ((2 * Real.pi * n * b : ℝ) * Complex.I)

noncomputable def radius (N : ℕ) : ℝ :=
  Real.sin (Real.pi / 3) / (4 * Real.pi * N)

noncomputable def lowerAmplitude (N : ℕ) : ℝ :=
  max 0 (Real.sin (Real.pi / 3) / 2 *
    (Chebyshev.theta ((N - 1 : ℕ) : ℝ) - Real.log 3))

theorem main :
    (∃ χ : DirichletCharacter ℝ 3, χ ≠ 1 ∧ ∀ a, χ a = signThree a) ∧
      (∀ N : ℕ, 0 < N →
        2 * radius N * lowerAmplitude N ^ 2 ≤
          ∫ b in (1 / 3 - 1 / (N : ℝ))..(1 / 3 + 1 / (N : ℝ)), ‖exponentialSum N b‖ ^ 2) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        c * N ≤ ∫ b in (1 / 3 - 1 / (N : ℝ))..(1 / 3 + 1 / (N : ℝ)), ‖exponentialSum N b‖ ^ 2 := by
  sorry

end OMA.S_mo_504287
