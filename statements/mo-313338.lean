import Mathlib

/-! Source: https://mathoverflow.net/questions/313338 -/

namespace OMA.S_mo_313338

open MeasureTheory Filter
open scoped ENNReal MeasureTheory Topology

/-- The point at time zero is omitted because it is null for Lebesgue time measure. -/
abbrev Time (T : ℝ) := Set.Ioc (0 : ℝ) T

def rectangles {Ω : Type} (T : ℝ) (F : ℝ → MeasurableSpace Ω) :
    Set (Set (Time T × Ω)) :=
  {s | ∃ (a b : ℝ) (E : Set Ω), MeasurableSet[F a] E ∧
    s = {p | (p.1 : ℝ) ∈ Set.Ioc a b ∧ p.2 ∈ E}}

noncomputable def elementary {Ω : Type} (T : ℝ) (F : ℝ → MeasurableSpace Ω)
    (μ : @Measure (Time T × Ω) (MeasurableSpace.generateFrom (rectangles T F)))
    [IsFiniteMeasure μ] : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {f | ∃ (s : Set (Time T × Ω)) (hs : s ∈ rectangles T F) (c : ℝ),
    f = indicatorConstLp 2 (MeasurableSpace.measurableSet_generateFrom hs) (measure_ne_top μ s) c}

/-- Elementary predictable processes are dense in the square-integrable predictable space, and their integral extends uniquely by the isometry. -/
theorem main : ∀ (Ω : Type) (T : ℝ) (F : ℝ → MeasurableSpace Ω), Monotone F →
    ∀ (μ : @Measure (Time T × Ω) (MeasurableSpace.generateFrom (rectangles T F)))
      [IsFiniteMeasure μ],
      Dense ((elementary T F μ : Submodule ℝ (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ)) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        (J : elementary T F μ →ₗᵢ[ℝ] H),
        ∃! K : Lp ℝ 2 μ →ₗᵢ[ℝ] H, ∀ g : elementary T F μ, K g.val = J g := by sorry

end OMA.S_mo_313338
