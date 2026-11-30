import OMAStatements.S_mo_119182


open OMA.S_mo_119182

private theorem a_pos (q : ℝ) (hq : 0 < q) (p : ℕ) : 0 < a q p := by
  induction p with
  | zero => simp [a]
  | succ p ih =>
    rw [a]
    positivity

private theorem b_pos (q : ℝ) (hq : 0 < q) (p : ℕ) : 0 < b q p := by
  induction p with
  | zero => rw [b]; positivity
  | succ p ih =>
    rw [b]
    have := a_pos q hq (p + 1)
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  intro n M N hn hN₀ hM₁ hN hM
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn0 := ne_of_gt hnpos
  let t := M (n - 1)
  change N 0 = 1 + ((n : ℝ) - 1) / n * t at hN₀
  change M 1 = 1 + ((n : ℝ) - 2) / n * t + (2 : ℝ) / n * N 0 at hM₁
  have hN' (p : ℕ) (hp : p ≤ n - 2) :
      t - N p = (t / n - 1) * a n p := by
    induction p with
    | zero =>
      rw [hN₀, a]
      field_simp
      ring
    | succ p ih =>
      have e := hN (p + 1) (by omega) hp
      rw [Nat.add_sub_cancel] at e
      change N (p + 1) =
        1 + ((n : ℝ) - ↑(p + 1 : ℕ) - 1) / n * t +
          ↑(p + 1 : ℕ) / n * N p at e
      rw [e, a, Nat.cast_add, Nat.cast_one]
      have he : N p = t - (t / n - 1) * a n p := by linarith [ih (by omega)]
      rw [he]
      field_simp
      ring
  have hM' (p : ℕ) (hp : p ≤ n - 2) :
      t - M (p + 1) = (t / n - 1) * b n p - a n p := by
    induction p with
    | zero =>
      have he : N 0 = t - (t / n - 1) * a n 0 := by linarith [hN' 0 (by omega)]
      rw [hM₁, he, a, b]
      field_simp
      ring
    | succ p ih =>
      have e := hM (p + 1 + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at e
      change M (p + 1 + 1) =
        1 + ((n : ℝ) - ↑(p + 1 + 1 : ℕ) - 1) / n * t +
          2 / n * N (p + 1) + (↑(p + 1 + 1 : ℕ) - 1) / n * M (p + 1) at e
      rw [e, b, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have eN : N (p + 1) = t - (t / n - 1) * a n (p + 1) := by
        linarith [hN' (p + 1) hp]
      have eM : M (p + 1) = t - ((t / n - 1) * b n p - a n p) := by
        linarith [ih (by omega)]
      rw [eN, eM]
      simp only [a]
      field_simp
      ring
  have hfinal := hM' (n - 2) le_rfl
  rw [show n - 2 + 1 = n - 1 by omega] at hfinal
  change t - t = _ at hfinal
  have hbp := ne_of_gt (b_pos n hnpos (n - 2))
  have hd : t / n - 1 = a n (n - 2) / b n (n - 2) := by
    apply (eq_div_iff hbp).mpr
    linarith
  have ht : t = (n : ℝ) * (1 + a n (n - 2) / b n (n - 2)) := by
    rw [← hd]
    field_simp
    ring
  exact ht
