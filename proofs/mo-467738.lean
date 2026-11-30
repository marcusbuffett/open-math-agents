import OMAStatements.S_mo_467738

open Set OMA.S_mo_467738

theorem OMA.solution : type_of% @OMA.S_mo_467738.main := by
  intro F D hF x v y w T ε m hT hε hm hx hy heq happ hSlope
  have estimate (z u : ℝ → ℝ) (C : ℝ)
      (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (u t) t)
      (hC : ∀ t ∈ Icc 0 T, |residualDefect D z u t| ≤ C) :
      |F (z T, T) - F (z 0, 0)| ≤ C * T := by
    have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivAt (fun s => F (z s, s)) (residualDefect D z u t) t :=
      HasFDerivAt.comp_hasDerivAt t (hF (z t, t)) ((hz t ht).prodMk (hasDerivAt_id t))
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).differentiableAt)
      (fun t ht => by rw [(hd t ht).deriv, Real.norm_eq_abs]; exact hC t ht)
      (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
    simpa [Real.norm_eq_abs, abs_of_nonneg hT] using h
  have hxconst : F (x T, T) = F (x 0, 0) := by
    have h := estimate x v 0 hx (fun t ht => by rw [heq t ht, abs_zero])
    simpa [sub_eq_zero] using h
  have hyerr := estimate y w ε hy happ
  have lower (a b : ℝ) (hab : a < b)
      (h : ∀ z ∈ Icc a b, m ≤ |horizontalSlope D z T|) :
      m * |b - a| ≤ |F (b, T) - F (a, T)| := by
    have hd (z : ℝ) : HasDerivAt (fun s => F (s, T)) (horizontalSlope D z T) z :=
      HasFDerivAt.comp_hasDerivAt z (hF (z, T)) ((hasDerivAt_id z).prodMk (hasDerivAt_const z T))
    obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope (fun s => F (s, T))
      (fun z => horizontalSlope D z T) hab
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    have hs := h c (Ioo_subset_Icc_self hc)
    rw [hval, abs_div, abs_of_pos (sub_pos.mpr hab)] at hs
    rw [abs_of_pos (sub_pos.mpr hab)]
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp hs
  have hfinal : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    rcases lt_trichotomy (x T) (y T) with hlt | he | hgt
    · exact lower _ _ hlt (by simpa [uIcc_of_le hlt.le] using hSlope)
    · simp [he]
    · have h := lower _ _ hgt (by simpa [uIcc_comm (x T) (y T), uIcc_of_le hgt.le] using hSlope)
      simpa only [abs_sub_comm] using h
  calc
    m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := hfinal
    _ ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := by
      rw [hxconst]
      exact (abs_sub_le _ (F (y 0, 0)) _).trans (by linarith)
