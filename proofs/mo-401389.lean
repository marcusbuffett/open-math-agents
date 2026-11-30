import OMAStatements.S_mo_401389

open OMA.S_mo_401389

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  have initial : boundary 0 x y = 1 := by
    by_cases h : x = y
    · simp [boundary, h, hermite]
    · simp [boundary, h, hermite]
      field_simp [sub_ne_zero.mpr h]
  have step (n : ℕ) :
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) =
        boundary (n + 1) x y - boundary n x y := by
    by_cases h : x = y
    · subst y
      unfold boundary
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ (2 : ℝ) n]
      rw [hermite]
      cases n with
      | zero => norm_num [hermite]; ring
      | succ n =>
        push_cast
        field_simp
        rw [hermite]
        push_cast
        ring
    · unfold boundary
      simp only [if_neg h]
      rw [hermite, hermite, Nat.factorial_succ, pow_succ (2 : ℝ) (n + 1)]
      push_cast
      field_simp [sub_ne_zero.mpr h]
      ring
  induction N with
  | zero => simp [initial, hermite]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hs :
        t ^ (n + 1) * hermite (n + 1) x * hermite (n + 1) y /
          (2 ^ (n + 1) * (n + 1).factorial) =
          t ^ (n + 1) * (boundary (n + 1) x y - boundary n x y) := by
      rw [← step]
      ring
    rw [hs, pow_succ t]
    ring
