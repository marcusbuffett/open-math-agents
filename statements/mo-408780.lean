import Mathlib

/-!
# Covering number bound for the Sobolev space $W^{1,1}(E)$, with $E \subset \mathbb{R}^n$

Source: https://mathoverflow.net/questions/408780
Credit: @marcusbuffett

The interval (0,1) gives a counterexample to a finite bound in the
requested Sobolev metric. Even the smooth functions in the open
Sobolev ball evade every finite collection of covering balls. Centers
are represented by their function and weak derivative, and the
conclusion permits any integrable pairs as centers.
-/

namespace OMA.S_mo_408780

open MeasureTheory Set
open scoped ContDiff

abbrev Data := (ℝ → ℝ) × (ℝ → ℝ)
def domain : Set ℝ := Ioo 0 1

def IntegrableData (u : Data) : Prop :=
  IntegrableOn u.1 domain ∧ IntegrableOn u.2 domain

noncomputable def normData (u : Data) : ℝ :=
  (∫ x in domain, |u.1 x|) + (∫ x in domain, |u.2 x|)

noncomputable def distData (u v : Data) : ℝ := normData (u - v)

theorem main :
    ∀ (M ε : ℝ), 0 < M → 0 < ε → ε < M / 2 →
      ∀ (k : ℕ) (centers : Fin k → Data), (∀ i, IntegrableData (centers i)) →
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ domain ∧
        normData (f, deriv f) < M ∧
        ∀ i, ε < distData (f, deriv f) (centers i) := by
  sorry

end OMA.S_mo_408780
