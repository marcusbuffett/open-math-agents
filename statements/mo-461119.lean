import Mathlib

/-!
# Does Kobayashi isometry map preserve complex geodesics?

Source: https://mathoverflow.net/questions/461119
Credit: @marcusbuffett
-/

namespace OMA.S_mo_461119

open scoped BigOperators

open Complex
open scoped ComplexConjugate

def disk : Set ℂ := Metric.ball 0 1

/-- The hyperbolic tangent of the Kobayashi distance of the unit disk.
For the bidisk the corresponding separation is the maximum of the two. -/
noncomputable def separation (z w : ℂ) : ℝ :=
  ‖(z - w) / (1 - conj w * z)‖

noncomputable def bidiskSeparation (z w : ℂ × ℂ) : ℝ :=
  max (separation z.1 w.1) (separation z.2 w.2)

def reflect (z : ℂ × ℂ) : ℂ × ℂ := (z.1, conj z.2)

def complexGeodesic (f : ℂ → ℂ × ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z => (f z).1) disk ∧
    AnalyticOnNhd ℂ (fun z => (f z).2) disk ∧
    ∀ z ∈ disk, ∀ w ∈ disk, bidiskSeparation (f z) (f w) = separation z w

/-- Reflecting the second coordinate preserves the bidisk distance.
The real and imaginary diameters of its diagonal disk are real geodesics,
but their images under this reflection do not belong to one complex geodesic. -/
theorem main :
    Function.Involutive reflect ∧
    (∀ z ∈ disk ×ˢ disk, reflect z ∈ disk ×ˢ disk) ∧
    (∀ z w, bidiskSeparation (reflect z) (reflect w) = bidiskSeparation z w) ∧
    complexGeodesic (fun z => (z, z)) ∧
    (∀ s t : ℝ, -1 < s → s ≤ t → t < 1 →
       Real.artanh (bidiskSeparation (s, s) (t, t)) = Real.artanh t - Real.artanh s ∧
       Real.artanh (bidiskSeparation (s * I, s * I) (t * I, t * I)) =
         Real.artanh t - Real.artanh s) ∧
    ¬ ∃ f : ℂ → ℂ × ℂ, complexGeodesic f ∧
      (∀ t : ℝ, |t| < 1 → ∃ z ∈ disk, f z = reflect (t, t)) ∧
      (∀ t : ℝ, |t| < 1 → ∃ z ∈ disk, f z = reflect (t * I, t * I)) := by
  sorry

end OMA.S_mo_461119
