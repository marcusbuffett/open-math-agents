import OMAStatements.S_mo_332756
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_332756.main := by
  intro Ω E _ _ μ f C c N hC hc hmax
  have hr : Real.exp (-2 * c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  constructor
  · let block (j : ℕ) : Set Ω := {ω | ∃ n ≤ N + 2 * j + 1, (N + 2 * j : ℝ) ≤ ‖f n ω‖}
    have hsub : {ω | ∃ n ≥ N, (n : ℝ) < ‖f n ω‖} ⊆ ⋃ j, block j := by
      rintro ω ⟨n, hn, hω⟩
      let j := (n - N) / 2
      have hl : N + 2 * j ≤ n := by dsimp [j]; omega
      have hu : n ≤ N + 2 * j + 1 := by dsimp [j]; omega
      exact mem_iUnion.mpr ⟨j, n, hu, (by exact_mod_cast hl : (N + 2 * j : ℝ) ≤ n).trans hω.le⟩
    have hb (j : ℕ) : μ (block j) ≤ ENNReal.ofReal
        ((C * Real.exp (-c * ((N : ℝ) - 1))) * Real.exp (-2 * c) ^ j) := by
      let m := N + 2 * j
      have he : (m : ℝ) - 1 ≤ (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith
      have h₁ := hmax (m + 1) (by omega) m (by positivity)
      change μ (block j) ≤ _
      apply (show μ (block j) ≤ ENNReal.ofReal
        (C * Real.exp (-c * (m : ℝ) ^ 2 / ((m : ℝ) + 1))) from by simpa [block, m] using h₁).trans
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        -c * (m : ℝ) ^ 2 / ((m : ℝ) + 1) ≤ -c * ((m : ℝ) - 1) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonpos_left he (by linarith)
        _ = _ := by push_cast [m]; ring
    have hg := (summable_geometric_of_lt_one (Real.exp_pos (-2 * c)).le hr).mul_left
      (C * Real.exp (-c * ((N : ℝ) - 1)))
    calc
      _ ≤ μ (⋃ j, block j) := measure_mono hsub
      _ ≤ ∑' j, μ (block j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal
          ((C * Real.exp (-c * ((N : ℝ) - 1))) * Real.exp (-2 * c) ^ j) := ENNReal.tsum_le_tsum hb
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg, tsum_mul_left,
          tsum_geometric_of_lt_one (Real.exp_pos _).le hr, div_eq_mul_inv, mul_assoc]
  · intro hc'
    let r := Real.exp (-c)
    have h₀ : 0 < r := Real.exp_pos _
    have h₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlow : 7 / 8 ≤ r := by
      have he := Real.add_one_le_exp (-c)
      linarith
    have hφ : r * (1 + r) > 1 := by nlinarith [sq_nonneg (r - 7 / 8)]
    have hA : Real.exp (-c * ((N : ℝ) - 1)) = Real.exp (-c * N) / r := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    have hB : Real.exp (-2 * c) = r ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hA, hB, div_div]
    apply (div_lt_div_iff₀ (mul_pos h₀ (sub_pos.mpr (by nlinarith))) (sub_pos.mpr h₁)).mpr
    have ht : 1 - r < r * (1 - r ^ 2) := by
      nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hφ)]
    simpa using mul_lt_mul_of_pos_left ht (Real.exp_pos (-c * N))
