import Mathlib

/-!
# When is a first-order proportional delay differential equation equivalent to a higher-order ordinary differential equation?

Source: https://mathoverflow.net/questions/483610
Credit: @marcusbuffett

For formal Taylor series, a linear proportional-delay equation can be
converted to an Euler differential equation whenever its coefficient
multipliers vanish at exactly the specified finite set of indices.
The second assertion gives the fourth-derivative form for the Simpson
equation in the question, with its prescribed constant term.
-/

namespace OMA.S_mo_483610

open PowerSeries
open scoped PowerSeries

noncomputable def delay (r a b c d : ℝ) (f : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  X * (C a * derivative ℝ f + C b * rescale r (derivative ℝ f)) +
    C c * f + C d * rescale r f

noncomputable def symbol (r a b c d : ℝ) (n : ℕ) : ℝ :=
  a * n + b * r ^ (n - 1) * n + c + d * r ^ n

noncomputable def euler (e : ℕ) (f : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  X * derivative ℝ f - C (e : ℝ) * f

theorem main :
    (∀ (r a b c d : ℝ) (roots : List ℕ),
      (∀ n, symbol r a b c d n = 0 ↔ n ∈ roots) →
      ∀ f : ℝ⟦X⟧, delay r a b c d f = 0 ↔ roots.foldr euler f = 0) ∧
    (∀ (f : ℝ⟦X⟧) (c₀ : ℝ), coeff 0 f = c₀ →
      (delay (1 / 2) 1 2 (-5) 4 f + C c₀ = 0 ↔
        (derivative ℝ)^[4] f = 0)) := by
  sorry

end OMA.S_mo_483610
