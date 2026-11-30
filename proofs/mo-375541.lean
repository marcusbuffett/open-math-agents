import OMAStatements.S_mo_375541
import Mathlib

open OMA.S_mo_375541 Function

private theorem comparison : ∀ g h : Game, conwayLE g h ↔ value g ≤ value h
  | .zero, .zero => by simp [conwayLE, value]
  | .zero, .left _ => by simp [conwayLE, value]
  | .right _, .zero => by simp [conwayLE, value]
  | .right _, .left _ => by simp [conwayLE, value] <;> omega
  | .left a, .right b => by
    rw [conwayLE, comparison (.right b) a, comparison b (.left a)]
    simp only [value]
    omega
  | .left a, .left b => by
    rw [conwayLE, comparison (.left b) a]
    simp only [value]
    omega
  | .left a, .zero => by
    rw [conwayLE, comparison .zero a]
    simp only [value]
    omega
  | .right a, .right b => by
    rw [conwayLE, comparison b (.right a)]
    simp only [value]
    omega
  | .zero, .right b => by
    rw [conwayLE, comparison b .zero]
    simp only [value]
    omega
termination_by g h => sizeOf g + sizeOf h
decreasing_by all_goals (simp_wf <;> omega)

theorem OMA.solution : type_of% @OMA.S_mo_375541.main := by
  refine ⟨comparison, ?_, ?_⟩
  · have lefts (n : ℕ) : value (Game.left^[n] .zero) = (n : ℤ) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', value, ih]
        omega
    have rights (n : ℕ) : value (Game.right^[n] .zero) = -(n : ℤ) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', value, ih]
        omega
    intro z
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => exact lefts (n + 1)
    | negSucc n =>
      change value (Game.right^[n + 1] .zero) = Int.negSucc n
      rw [rights]
      omega
  · intro accelerated k
    induction k with
    | zero =>
      intro n hn
      have : n = 1 := hn
      subst n
      exact .stop
    | succ k ih =>
      intro n hn
      by_cases h : n = 1
      · subst n
        simpa [build] using PlaysToOne.stop (accelerated := accelerated)
      · rw [iterate_succ_apply] at hn
        have hg := ih _ hn
        by_cases hp : n % 2 = 0
        · simpa [build, h, hp] using PlaysToOne.even h hp hg
        · simpa [build, h, hp] using PlaysToOne.odd h hp hg
