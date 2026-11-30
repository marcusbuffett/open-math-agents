import OMAStatements.S_mo_369853
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM hbound x Q hx hQ
  dsimp only
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hQ' : 0 < (Q : ℝ) := by positivity
  have hsum (s : Finset ℕ) (f : ℕ → ℕ) :
      ‖∑ k ∈ s, a (f k)‖ ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ k ∈ s, ‖a (f k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ s, M := sum_le_sum fun k _ => hbound (f k)
      _ = _ := by simp
  have hrow (p : ℕ) :
      ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Icc 1 (x / p), a (p * k) -
            (1 / (x : ℂ)) * ∑ k ∈ Icc 1 x, a k‖ ≤ 2 * M := by
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, norm_div, Complex.norm_natCast, norm_one]
    have h1 : ‖∑ k ∈ Icc 1 (x / p), a (p * k)‖ ≤ ((x / p : ℕ) : ℝ) * M := by
      simpa using hsum (Icc 1 (x / p)) (fun k => p * k)
    have h2 : ‖∑ k ∈ Icc 1 x, a k‖ ≤ (x : ℝ) * M := by
      simpa using hsum (Icc 1 x) id
    have hpx : (p : ℝ) * ((x / p : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (Nat.mul_div_le x p)
    have hl : (p : ℝ) / x * ‖∑ k ∈ Icc 1 (x / p), a (p * k)‖ ≤ M := by
      calc
        _ ≤ (p : ℝ) / x * (((x / p : ℕ) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ M := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hx']
          simpa only [mul_assoc, mul_comm M] using mul_le_mul_of_nonneg_right hpx hM
    have hu : 1 / (x : ℝ) * ‖∑ k ∈ Icc 1 x, a k‖ ≤ M := by
      calc
        _ ≤ 1 / (x : ℝ) * ((x : ℝ) * M) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = M := by field_simp
    linarith
  have first :
      (∑ p ∈ Q.primesLE,
          ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
            (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖) / (Q : ℝ) ≤
        2 * M * ((Nat.primeCounting Q : ℝ) / Q) := by
    calc
      _ ≤ (∑ _p ∈ Q.primesLE, 2 * M) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun p _ => hrow p) hQ'.le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]; ring
  refine ⟨first, first.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (Q : ℝ)) (by exact_mod_cast hQ)
  rw [Nat.floor_natCast] at hpi
  calc
    _ ≤ (Real.log 4 * Q / Real.log (Real.sqrt Q) + Real.sqrt Q) / (Q : ℝ) :=
      div_le_div_of_nonneg_right hpi hQ'.le
    _ = _ := by rw [add_div, mul_div_right_comm, mul_div_cancel_right₀ _ hQ'.ne']
