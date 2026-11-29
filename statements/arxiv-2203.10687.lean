import Mathlib

open MeasureTheory Metric

namespace OMA.S_arxiv_2203_10687

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def ballVolume (m : ℕ) (r : ℝ) : ℝ :=
  (volume : Measure (Space m)).real (closedBall 0 r)

/-- The spherical surface measure on the radius-(r) sphere, regarded as
a measure in the ambient space. Radial dilation gives its surface Jacobian. -/
noncomputable def surface (m : ℕ) (r : ℝ) : Measure (Space m) :=
  ENNReal.ofReal (r ^ (m - 1)) •
    (volume : Measure (Space m)).toSphere.map (fun x : sphere (0 : Space m) 1 => r • (x : Space m))

noncomputable def surfaceArea (m : ℕ) (r : ℝ) : ℝ := (surface m r).real Set.univ

/-- Proposition 11 of Yuen-Kwok Chan, *A Constructive Brownian Limit Theorem*
(https://arxiv.org/abs/2203.10687). Ball volumes and sphere areas scale by
their respective dimensions, and the unit sphere has the indicated
closed form in even and odd dimensions. -/
theorem main :
    ∀ (m : ℕ), 2 ≤ m → ∀ (r : ℝ), 0 < r →
      ballVolume m r = r ^ m * ballVolume m 1 ∧
      surfaceArea m r = r ^ (m - 1) * surfaceArea m 1 ∧
      ballVolume m 1 = surfaceArea m 1 / m ∧
      (∀ k : ℕ, m = 2 * k →
        surfaceArea m 1 = (m : ℝ) * Real.pi ^ k / k.factorial) ∧
      (∀ k : ℕ, m = 2 * k + 1 →
        surfaceArea m 1 = 2 ^ (k + 1) * Real.pi ^ k / (m - 2).doubleFactorial) := by
  sorry

end OMA.S_arxiv_2203_10687
