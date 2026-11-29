import OMAStatements.S_arxiv_2307_02515

open OMA.S_arxiv_2307_02515
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ _ _ _ _ _ _ w x y z a b c d C hC h hX hY hZ
  intro ε hε
  have hδ : 0 < ε / (3 * C) := div_pos hε (by positivity)
  obtain ⟨Mx, hx⟩ := hX _ hδ
  obtain ⟨My, hy⟩ := hY _ hδ
  obtain ⟨Mz, hz⟩ := hZ _ hδ
  refine ⟨max Mx (max My Mz), ?_⟩
  intro m hm n
  let s := Finset.range (m + 1)
  let t : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  have ht : 0 ≤ t := by positivity
  have center (u : ℕ → X) (v : X) :
      t • (∑ i ∈ s, (u (n + i) - v)) = t • (∑ i ∈ s, u (n + i)) - v := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel : t * ↑(m + 1) = 1 := inv_mul_cancel₀ hn
    rw [hcancel, one_smul]
  let W := t • (∑ i ∈ s, (w (n + i) - a))
  let A := t • (∑ i ∈ s, (x (n + i) - b))
  let B := t • (∑ i ∈ s, (y (n + i) - c))
  let D := t • (∑ i ∈ s, (z (n + i) - d))
  have bound :
      -(C • (A + B + D)) ≤ W ∧ W ≤ C • (A + B + D) := by
    have combine :
        t • (∑ i ∈ s, C • ((x (n + i) - b) + (y (n + i) - c) + (z (n + i) - d))) =
          C • (A + B + D) := by
      simp only [A, B, D, ← Finset.smul_sum, Finset.sum_add_distrib, ← smul_add]
      rw [smul_comm]
    constructor
    · have lower := Finset.sum_le_sum (s := s) fun i _ => (h (n + i)).1.le
      rw [Finset.sum_neg_distrib] at lower
      have := smul_le_smul_of_nonneg_left lower ht
      rwa [smul_neg, combine] at this
    · have upper := Finset.sum_le_sum (s := s) fun i _ => (h (n + i)).2.le
      have := smul_le_smul_of_nonneg_left upper ht
      rwa [combine] at this
  have habs : |W| ≤ C • (A + B + D) := sup_le bound.2 (neg_le.mp bound.1)
  have hnorm := norm_le_norm_of_abs_le_abs (habs.trans (le_abs_self _))
  have ha : ‖A‖ < ε / (3 * C) := by
    dsimp only [A]
    rw [center]
    exact hx m (by omega) n
  have hb : ‖B‖ < ε / (3 * C) := by
    dsimp only [B]
    rw [center]
    exact hy m (by omega) n
  have hd : ‖D‖ < ε / (3 * C) := by
    dsimp only [D]
    rw [center]
    exact hz m (by omega) n
  change ‖t • (∑ i ∈ s, w (n + i)) - a‖ < ε
  rw [← center]
  change ‖W‖ < ε
  calc
    ‖W‖ ≤ ‖C • (A + B + D)‖ := hnorm
    _ = C * ‖A + B + D‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC]
    _ ≤ C * (‖A‖ + ‖B‖ + ‖D‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (norm_add_le (A + B) D).trans (add_le_add_left (norm_add_le A B) _)
    _ < ε := by
      calc
        _ < C * (3 * (ε / (3 * C))) := mul_lt_mul_of_pos_left (by linarith) hC
        _ = ε := by field_simp
