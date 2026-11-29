import OMAStatements.S_arxiv_2509_16868

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a ha hl hc i k
  have hnat (n : ℕ) : a (i - n) * a (i + n) ≤ a i ^ 2 := by
    by_cases hleft : 0 < a (i - n)
    swap
    · rw [le_antisymm (le_of_not_gt hleft) (ha _), zero_mul]
      positivity
    by_cases hright : 0 < a (i + n)
    swap
    · rw [le_antisymm (le_of_not_gt hright) (ha _), mul_zero]
      positivity
    have hpos : ∀ j : ℤ, i - n ≤ j → j ≤ i + n → 0 < a j :=
      fun j hj₁ hj₂ => hc _ j _ hj₁ hj₂ hleft hright
    let L : ℤ → ℝ := fun j => Real.log (a j)
    have hstep (j : ℤ) (h₁ : i - n ≤ j - 1) (h₂ : j + 1 ≤ i + n) :
        L (j + 1) - L j ≤ L j - L (j - 1) := by
      have hml := Real.log_le_log
        (mul_pos (hpos (j - 1) h₁ (by omega)) (hpos (j + 1) (by omega) h₂)) (hl j)
      rw [Real.log_mul (hpos (j - 1) h₁ (by omega)).ne'
        (hpos (j + 1) (by omega) h₂).ne', Real.log_pow] at hml
      norm_num at hml
      dsimp [L]
      linarith
    have hmono (j : ℤ) (d : ℕ) (h₁ : i - n ≤ j) (h₂ : j + d + 1 ≤ i + n) :
        L (j + d + 1) - L (j + d) ≤ L (j + 1) - L j := by
      induction d with
      | zero => simp
      | succ d ih =>
        push_cast at h₂ ⊢
        apply le_trans _ (ih (by omega))
        have hs := hstep (j + d + 1) (by omega) (by omega)
        rw [show j + (d : ℤ) + 1 - 1 = j + d by omega] at hs
        simpa only [add_assoc, add_sub_cancel_right] using hs
    have hmid (m : ℕ) (hm : m ≤ n) : L (i - m) + L (i + m) ≤ 2 * L i := by
      induction m with
      | zero => simp; linarith
      | succ m ih =>
        have hd := hmono (i - (m + 1 : ℕ)) (2 * m + 1) (by omega) (by omega)
        push_cast at hd ⊢
        have he₁ : i - (↑m + 1) + (2 * (m : ℤ) + 1) + 1 = i + (m + 1) := by omega
        have he₂ : i - (↑m + 1) + (2 * (m : ℤ) + 1) = i + m := by omega
        have he₃ : i - (↑m + 1) + 1 = i - m := by omega
        rw [he₁, he₂, he₃] at hd
        linarith [ih (by omega)]
    apply (Real.log_le_log_iff (mul_pos hleft hright) (pow_pos (hpos i (by omega) (by omega)) _)).mp
    rw [Real.log_mul hleft.ne' hright.ne', Real.log_pow]
    exact hmid n le_rfl
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n + 1) : ℤ) by omega, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact hnat (n + 1)
