import Mathlib

/-!
# Property of Lie Algebroid Morphism?

Source: https://mathoverflow.net/questions/253665
Credit: @marcusbuffett

The identity of the tangent Lie algebroid of the real line is a Lie
algebroid morphism. Here sections are written in the coordinate frame
of the tangent line. The proposed pointwise identity would have to
hold for these sections and this morphism.
-/

namespace OMA.S_mo_253665

noncomputable def tangentBracket (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv b x - b x * deriv a x

theorem main :
    ∃ (a b a' b' : ℝ → ℝ) (x : ℝ),
      ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ a' ∧ ContDiff ℝ ⊤ b' ∧
      a x = a' x ∧ b x = b' x ∧ tangentBracket a b x ≠ tangentBracket a' b' x := by
  sorry

end OMA.S_mo_253665
