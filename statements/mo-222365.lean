import Mathlib

/-!
# Puzzling behaviour of a recursively defined sequence of functions

Source: https://mathoverflow.net/questions/222365
Credit: @marcusbuffett

The identities are over a field so they also apply to the formal
parameter in a Laurent-series field. The explicit rational coefficients
are the four coefficients from the appendix of the question.
-/

namespace OMA.S_mo_222365

def R0 {K : Type} [Field K] (z q : K) : K :=
  (1 + q - q ^ 2 - z * q - 2 * z * q ^ 2) / ((1 - 3 * q ^ 2) * (1 - z) * (1 - 2 * q * z))

def R1 {K : Type} [Field K] (z q : K) : K :=
  (1 - q) / ((1 - z) * (1 - 2 * q))

def R2 {K : Type} [Field K] (z q : K) : K :=
  (1 + 2 * q) * (q - z) * (1 - q * z) / ((1 - 3 * q ^ 2) * (z - 2 * q) * (1 - 2 * q * z))

def R3 {K : Type} [Field K] (z q : K) : K :=
  (1 - 2 * q ^ 2) / ((1 - 2 * q) * (1 - 3 * q ^ 2) * (z - 2 * q))

def step {K : Type} [Field K] (q : K) (F : K → K) (z : K) : K :=
  R0 z q + q * R1 z q * F q + q ^ 2 * R2 z q * F (q * z) + q ^ 3 * R3 z q * F (2 * q ^ 2)

def solveB {K : Type} [Field K] (q a : K) : K :=
  ((1 - q * R1 q q) * a - R0 q q) / (q ^ 3 * R3 q q)

def solveA {K : Type} [Field K] (q b : K) : K :=
  (R0 q q + q ^ 3 * R3 q q * b) / (1 - q * R1 q q)

def eliminateB {K : Type} [Field K] (q : K) (F : K → K) (z : K) : K :=
  R0 z q + q * R1 z q * F q + q ^ 2 * R2 z q * F (q * z) + q ^ 3 * R3 z q * solveB q (F q)

def eliminateA {K : Type} [Field K] (q : K) (F : K → K) (z : K) : K :=
  R0 z q + q * R1 z q * solveA q (F (2 * q ^ 2)) +
    q ^ 2 * R2 z q * F (q * z) + q ^ 3 * R3 z q * F (2 * q ^ 2)

theorem main :
    ∀ (K : Type) [Field K] (q : K),
      q ^ 3 * R3 q q ≠ 0 → 1 - q * R1 q q ≠ 0 →
      (∀ F, eliminateB q F q = F q) ∧
      (∀ n : ℕ, ((eliminateB q)^[n] (fun _ => 0)) q = 0) ∧
      step q (fun _ => 0) q = R0 q q ∧
      (∀ F, eliminateA q F q = solveA q (F (2 * q ^ 2))) ∧
      (∀ F, eliminateA q F = F ↔ step q F = F) := by
  sorry

end OMA.S_mo_222365
