import OMAStatements.S_mo_154976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154976.main := by
  intro X _ _ _ _ T hT
  let terms (x : X) (k : ℕ) := ‖(T ^ k) x‖
  let N (x : X) := ∑' k, terms x k
  have hub (x : X) (k : ℕ) : terms x k ≤ ‖T ^ k‖ * ‖x‖ := (T ^ k).le_opNorm x
  have hsum (x : X) : Summable (terms x) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hub x) (hT.mul_right _)
  have hsmul (r : ℝ) (x : X) : N (r • x) = |r| * N x := by
    simp only [N, terms, map_smul, norm_smul, Real.norm_eq_abs, tsum_mul_left]
  have hadd (x y : X) (n : ℕ) : terms (x + y) n ≤ terms x n + terms y n := by
    simpa only [terms, map_add] using norm_add_le ((T ^ n) x) ((T ^ n) y)
  have hpow (x : X) (n : ℕ) : terms (T x) n = terms x (n + 1) := by
    simp [terms]
  have hzero (x : X) : terms x 0 = ‖x‖ := by simp [terms]
  refine ⟨N, ∑' k, ‖T ^ k‖, ?_, hsmul, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rw [← hzero x]
      exact (hsum x).le_tsum 0 (fun _ _ ↦ norm_nonneg _)
    · rw [← tsum_mul_right]
      exact (hsum x).tsum_le_tsum (hub x) (hT.mul_right _)
  · intro x y
    exact ((hsum (x + y)).tsum_le_tsum (hadd x y) ((hsum x).add (hsum y))).trans_eq
      ((hsum x).tsum_add (hsum y))
  · intro x y hx hy hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [N, terms] at hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [N, terms] at hy
    have hray : ¬ SameRay ℝ x y := by
      intro h
      obtain ⟨r, hr, rfl⟩ := h.exists_pos_left hx0 hy0
      rw [hsmul, abs_of_pos hr, hx, mul_one] at hy
      exact hne (by simp [hy])
    have hstrict := (hsum (x + y)).tsum_lt_tsum (hadd x y)
      (i := 0) (by simpa only [hzero] using norm_add_lt_of_not_sameRay hray)
      ((hsum x).add (hsum y))
    rw [(hsum x).tsum_add (hsum y)] at hstrict
    change N (x + y) < N x + N y at hstrict
    rw [hsmul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith
  · intro x
    have hsplit := (hsum x).tsum_eq_zero_add
    simp_rw [← hpow] at hsplit
    change N x = terms x 0 + N (T x) at hsplit
    linarith [norm_nonneg ((T ^ (0 : ℕ)) x)]
