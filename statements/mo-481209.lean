import Mathlib

/-!
# Can one parameterize transition rate matrices such that the stable distribution becomes independent of the transition rates?

Source: https://mathoverflow.net/questions/481209
Credit: @marcusbuffett
-/

namespace OMA.S_mo_481209

open scoped BigOperators

/-- The positive and negative parts of the stationarity coefficient in a column. -/
def high {n : ℕ} (π : Fin n → ℝ) (i j : Fin n) : ℝ := max (π i - π j) 0

def low {n : ℕ} (π : Fin n → ℝ) (i j : Fin n) : ℝ := max (π j - π i) 0

noncomputable def highMass {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, high π i j * r i j

noncomputable def lowMass {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, low π i j * r i j

/-- A column's higher and lower rates each contribute a common prescribed mass.
Rates between equal-weight states may be freely assigned. -/
noncomputable def rate {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if π i = π j then r i j
  else if 0 < highMass π r j ∧ 0 < lowMass π r j then
    (if π j < π i then t j / highMass π r j else t j / lowMass π r j) * r i j
  else 0

noncomputable def parametrized {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then -(∑ k ∈ Finset.univ.erase j, rate π r t k j)
    else rate π r t i j

/-- The column-sum and left-stationarity equations are as written in the question. -/
def stationaryRates {n : ℕ} (π : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ K i j) ∧ (∀ j, ∑ i, K i j = 0) ∧
    (∀ j, ∑ i, π i * K i j = 0)

/-- All the parameters are nonnegative, with no further constraints. -/
theorem main : ∀ (n : ℕ) (π : Fin n → ℝ) (_hπ : ∀ i, 0 ≤ π i) (_hs : ∑ i, π i = 1),
    (∀ r t, (∀ i j, 0 ≤ r i j) → (∀ j, 0 ≤ t j) →
      stationaryRates π (parametrized π r t)) ∧
    (∀ K, stationaryRates π K → ∃ r t, (∀ i j, 0 ≤ r i j) ∧
      (∀ j, 0 ≤ t j) ∧ parametrized π r t = K) := by
  sorry

end OMA.S_mo_481209
