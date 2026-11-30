import OMAStatements.S_mo_478609

open OMA.S_mo_478609 Set

theorem OMA.solution : type_of% @OMA.S_mo_478609.main := by
  intro k hk
  let r : ℝ := 2 - 1 / (k + 1 : ℝ)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k + 1 := by linarith
  have hr1 : 1 < r := by
    dsimp [r]
    have : 1 / (k + 1 : ℝ) < 1 := (div_lt_iff₀ hkp).2 (by linarith)
    linarith
  have hr2 : r < 2 := by dsimp [r]; linarith [div_pos zero_lt_one hkp]
  have hr : 0 < r := by linarith
  refine ⟨2 / r, (lt_div_iff₀ hr).2 (by linarith), fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := 1 / (r * N)
  have hδ : 0 < δ := div_pos zero_lt_one (mul_pos hr hNR)
  have hδlt : δ < 1 / (N : ℝ) := by
    dsimp [δ]
    exact one_div_lt_one_div_of_lt hNR (by nlinarith)
  have hinv : 1 / (2 * (N : ℝ)) < δ := by
    dsimp [δ]
    exact one_div_lt_one_div_of_lt (mul_pos hr hNR) (by nlinarith)
  have hscale (i j : ℕ) : gridDist N i j / δ = r * |(i : ℝ) - j| := by
    dsimp [gridDist, δ]
    field_simp
  have hg (i j : ℕ) : ((max i j - min i j : ℕ) : ℝ) = |(i : ℝ) - j| := by
    rcases le_total i j with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  have hpositive (i j : ℕ) (hne : i ≠ j) : 0 < max i j - min i j := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [max_eq_right h.le, min_eq_left h.le] using Nat.sub_pos_of_lt h
    · simpa [max_eq_left h.le, min_eq_right h.le] using Nat.sub_pos_of_lt h
  have hedge (i j : ℕ) (hne : i ≠ j) (hcl : gridDist N i j ≤ (k : ℝ) * δ) :
      ((⌈gridDist N i j / δ⌉₊ : ℕ) : ℝ) * δ = (2 / r) * gridDist N i j := by
    let m := max i j - min i j
    have hm : 0 < m := hpositive i j hne
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hsc : gridDist N i j / δ = r * (m : ℝ) := by rw [hscale, hg i j]
    have hk' : r * (m : ℝ) ≤ k := by
      rw [← hsc]
      exact (div_le_iff₀ hδ).2 (by simpa only [mul_comm] using hcl)
    have hmk : (m : ℝ) < k + 1 := by nlinarith
    have hceil : ⌈gridDist N i j / δ⌉₊ = 2 * m := by
      apply (Nat.ceil_eq_iff (by omega : 2 * m ≠ 0)).2
      rw [hsc, Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul]
      push_cast
      constructor
      · have hdiv : (m : ℝ) / (k + 1 : ℝ) < 1 := (div_lt_iff₀ hkp).2 (by linarith)
        dsimp [r]
        nlinarith [show (1 / (k + 1 : ℝ)) * m = m / (k + 1 : ℝ) by ring]
      · nlinarith
    rw [hceil, Nat.cast_mul, Nat.cast_two]
    have hh := (div_eq_iff hδ.ne').mp hsc
    rw [hh]
    field_simp
  have hwalk (i j : ℕ) (w : ℝ) (hw : Walk k N δ i j w) :
      (2 / r) * gridDist N i j ≤ w := by
    induction hw with
    | nil i hi => simp [gridDist]
    | @step i j l w hi hj hij hcl rest ih =>
      rw [hedge i j hij hcl]
      have ht : gridDist N i l ≤ gridDist N i j + gridDist N j l := by
        unfold gridDist
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hNR.le
        convert abs_add_le ((i : ℝ) - j) ((j : ℝ) - l) using 1
        ring_nf
      exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by rw [mul_add]; linarith)
  have hadj (i : ℕ) : gridDist N i (i + 1) ≤ (k : ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    rw [hscale]
    push_cast
    have he : ((i : ℝ) - (i + 1)) = -1 := by ring
    rw [he]
    simpa using hr2.le.trans hkR
  have hpath (a t : ℕ) (ht : a + t ≤ N) :
      Walk k N δ a (a + t) ((2 / r) * (t : ℝ) / N) := by
    induction t generalizing a with
    | zero => simpa using Walk.nil (k := k) (N := N) (δ := δ) a (by simpa using ht)
    | succ t ih =>
      have hs := ih (a + 1) (by omega)
      have hp := Walk.step (by omega : a ≤ N) (by omega : a + 1 ≤ N)
        (by omega : a ≠ a + 1) (hadj a) hs
      rw [hedge _ _ (by omega) (hadj a)] at hp
      have hg1 : gridDist N a (a + 1) = 1 / N := by
        unfold gridDist
        push_cast
        rw [show (a : ℝ) - (a + 1) = -1 by ring]
        norm_num
      rw [hg1, show a + 1 + t = a + (t + 1) by omega] at hp
      convert hp using 1
      push_cast
      ring
  refine ⟨δ, hδ, hδlt.le, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ hne
    have h : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rw [← hg]
      exact_mod_cast hpositive i j hne
    exact hδlt.trans_le (div_le_div_of_nonneg_right h hNR.le)
  · intro x hx
    let a : ℝ := x * N + 1 / 2
    let i := ⌊a⌋₊
    have ha : 0 ≤ a := add_nonneg (mul_nonneg hx.1 hNR.le) (by norm_num)
    have htop : a < (N : ℝ) + 1 := by
      dsimp [a]
      have h := mul_le_mul_of_nonneg_right hx.2 hNR.le
      linarith
    have hi : i ≤ N := by
      have he : i < N + 1 := (Nat.floor_lt ha).2 (by push_cast; exact htop)
      omega
    refine ⟨i, hi, ?_⟩
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ hinv
    have hlow := Nat.floor_le ha
    have hhigh := Nat.lt_floor_add_one a
    change (i : ℝ) ≤ x * N + 1 / 2 at hlow
    change x * N + 1 / 2 < (i : ℝ) + 1 at hhigh
    have habs : |x * N - (i : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have he : x - (i : ℝ) / N = (x * N - i) / N := by field_simp
    rw [he, abs_div, abs_of_pos hNR, show 1 / (2 * (N : ℝ)) = (1 / 2) / N by field_simp]
    exact div_le_div_of_nonneg_right habs hNR.le
  · have hp := hpath 0 N (by omega)
    rw [zero_add, mul_div_cancel_right₀ _ hNR.ne'] at hp
    exact hp
  · intro w hw
    have h := hwalk 0 N w hw
    have hh : gridDist N 0 N = 1 := by simp [gridDist, abs_of_pos hNR, hNR.ne']
    simpa [hh] using h
