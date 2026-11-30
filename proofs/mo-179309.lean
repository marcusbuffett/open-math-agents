import OMAStatements.S_mo_179309

open OMA.S_mo_179309
open scoped BigOperators

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  constructor
  · intro n ε hε hε₁
    let w := ε / ((n : ℝ) + 2)
    have hw : 0 < w := by dsimp [w]; positivity
    let μ (i : Fin (n + 2)) := (if i = 0 then 1 - ε else 0) + w
    refine ⟨μ, ?_, ?_, ?_⟩
    · intro i
      dsimp [μ]
      split <;> linarith
    · have hmass : (↑(n + 2) : ℝ) * w = ε := by
        push_cast
        dsimp [w]
        field_simp
      calc
        (∑ i, μ i) = (1 - ε) + (↑(n + 2) : ℝ) * w := by
          simp [μ, sum_add_distrib, nsmul_eq_mul]
        _ = 1 := by rw [hmass]; ring
    · calc
        (∑ i, if i = 0 then 0 else μ i) ≤ ∑ _i : Fin (n + 2), w := by
          apply sum_le_sum
          intro i _
          by_cases hi : i = 0
          · simpa [hi] using hw.le
          · simp [μ, hi]
        _ = ε := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          dsimp [w]
          field_simp
  · intro n err ε h
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    calc
      (∑ i, err i) ≤ ∑ _i : Fin (n + 1), ε := sum_le_sum (fun i _ => h i)
      _ = ε * ((n : ℝ) + 1) := by simp [nsmul_eq_mul, Nat.cast_add, mul_comm]
