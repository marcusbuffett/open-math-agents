import OMAStatements.S_mo_390572

open OMA.S_mo_390572
open scoped BigOperators

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_390572.main := by
  intro m n rows hrows x q hx hrow hq
  let S (k : ℕ) := ∑ j ∈ range k, x j
  let y (j : ℕ) := ⌊S (j+1)⌋ - ⌊S j⌋
  have hy (j : ℕ) (hj : j < n) : y j = 0 ∨ y j = 1 := by
    have hS : S (j+1) = S j + x j := sum_range_succ _ _
    have hlow : ⌊S j⌋ ≤ ⌊S (j+1)⌋ := Int.floor_le_floor (by rw [hS]; linarith [(hx j hj).1])
    have hhigh : ⌊S (j+1)⌋ ≤ ⌊S j⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by rw [hS]; linarith [(hx j hj).2])
    dsimp [y]
    omega
  have htotal : ∑ j ∈ range n, y j = q := by
    change S n = (q : ℝ) at hq
    rw [sum_range_sub (fun k => ⌊S k⌋), hq]
    simp [S]
  have hinterval {l r : ℕ} (hlr : l ≤ r) {b : ℤ}
      (hb : ∑ j ∈ Ico l r, x j = (b : ℝ)) : ∑ j ∈ Ico l r, y j = b := by
    rw [sum_Ico_eq_sub x hlr] at hb
    change S r - S l = (b : ℝ) at hb
    have he : S r = S l + (b : ℝ) := by linarith
    rw [sum_Ico_sub (fun k => ⌊S k⌋) hlr, he, Int.floor_add_intCast]
    omega
  refine ⟨y, hy, ?_, htotal⟩
  intro i
  obtain ⟨l, r, hlr, hrn, hi | hi⟩ := hrows i
  · rw [hi]
    simpa using hinterval hlr (b := 1) (by simpa [hi] using hrow i)
  · have hsub : Ico l r ⊆ range n := by
      intro j hj
      exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le hrn)
    rw [hi]
    have hinner : ∑ j ∈ Ico l r, x j = ((q - 1 : ℤ) : ℝ) := by
      have h := sum_sdiff (f := x) hsub
      rw [← hi, hrow i, hq] at h
      push_cast
      linarith
    have h := sum_sdiff (f := y) hsub
    rw [hinterval hlr hinner, htotal] at h
    omega
