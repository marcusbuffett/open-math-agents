import OMAStatements.S_mo_426874

open OMA.S_mo_426874
open scoped BigOperators

open MeasureTheory Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_426874.main := by
  intro b hb _ ⟨C, k, hC, hk, bound⟩
  classical
  let δ := min (1 / 2 : ℝ) ((2 * C)⁻¹ ^ (1 / k))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : C * δ ^ k ≤ 1 / 2 := by
    have hpow : (((2 * C)⁻¹ : ℝ) ^ (1 / k)) ^ k = (2 * C)⁻¹ := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ (2 * C)⁻¹)]
      rw [one_div_mul_cancel (ne_of_gt hk), Real.rpow_one]
    have h := Real.rpow_le_rpow hδ.le (min_le_right (1 / 2 : ℝ) _) hk.le
    rw [hpow] at h
    calc
      C * δ ^ k ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left h hC.le
      _ = 1 / 2 := by field_simp
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hmpos' : 0 < m := by exact_mod_cast hmpos
  have hwidth : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmpos]
    have := (inv_lt_iff_one_lt_mul₀ hδ).mp hm
    simpa [mul_comm] using this
  let slab (j : Fin m) := Set.Icc ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m)
  have hslab (j : Fin m) : slab j ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    refine ⟨(by positivity : 0 ≤ (j.val : ℝ) / m) |>.trans hx.1, hx.2.trans ?_⟩
    rw [div_le_one hmpos]
    exact_mod_cast j.isLt
  have hcover (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∃ j : Fin m, x ∈ slab j := by
    let t := ⌊x * (m : ℝ)⌋₊
    have htlo : (t : ℝ) ≤ x * m := Nat.floor_le (mul_nonneg hx.1 hmpos.le)
    have hthi : x * (m : ℝ) < t + 1 := Nat.lt_floor_add_one _
    have hxt : x * (m : ℝ) ≤ m := by nlinarith [hx.2]
    by_cases ht : t < m
    · refine ⟨⟨t, ht⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hmpos).2 htlo
      · exact (le_div_iff₀ hmpos).2 hthi.le
    · have ht' : (m : ℝ) ≤ t := by exact_mod_cast (le_of_not_gt ht)
      have hlast : m - 1 < m := by omega
      refine ⟨⟨m - 1, hlast⟩, ?_, ?_⟩
      · apply (div_le_iff₀ hmpos).2
        exact (show ((m - 1 : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.sub_le _ _).trans (ht'.trans htlo)
      · apply (le_div_iff₀ hmpos).2
        push_cast [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have he : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
        exact hxt.trans he.ge
  let L : ℝ := (1 / (m : ℝ)) ^ (m * 2)
  have hL : 0 < L := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ (m * 2 + N) < L := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat (m * 2))
    obtain ⟨N, hN⟩ := (h.eventually (eventually_lt_nhds hL)).exists
    exact ⟨N, by simpa [Function.comp_def, add_comm] using hN⟩
  let I := (Fin m × Bool) ⊕ Fin N
  let cells : I → Set ℝ := Sum.elim (fun z ↦ slab z.1) (fun _ ↦ Set.Icc 0 1)
  let P : Set (I → ℝ) := Set.univ.pi cells
  let S := {a : I → ℝ | (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i, ∃ j, j ≠ i ∧ |a i - a j| < δ}
  have hdist (j : Fin m) {x y : ℝ} (hx : x ∈ slab j) (hy : y ∈ slab j) :
      |x - y| < δ := by
    have hlen : (((j.val : ℝ) + 1) / m) - (j.val : ℝ) / m = 1 / m := by ring
    exact abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
  have hPS : P ⊆ S := by
    intro a ha
    have hp (i : I) : a i ∈ cells i := ha i (Set.mem_univ i)
    have hall (i : I) : a i ∈ Set.Icc (0 : ℝ) 1 := by
      rcases i with ⟨j, e⟩ | i
      · exact hslab j (hp (Sum.inl (j, e)))
      · exact hp (Sum.inr i)
    refine ⟨hall, ?_⟩
    rintro (⟨j, e⟩ | i)
    · refine ⟨Sum.inl (j, !e), ?_, hdist j (hp (.inl (j, e))) (hp (.inl (j, !e)))⟩
      intro he
      have hbEq := congrArg Prod.snd (Sum.inl.inj he)
      cases e <;> contradiction
    · obtain ⟨j, hj⟩ := hcover (a (.inr i)) (hall (.inr i))
      exact ⟨.inl (j, false), by simp, hdist j hj (hp (.inl (j, false)))⟩
  have hvol : volume P = ENNReal.ofReal L := by
    rw [show P = Set.univ.pi cells by rfl, volume_pi_pi]
    have hcell (j : Fin m) : volume (slab j) = ENNReal.ofReal (1 / (m : ℝ)) := by
      rw [show slab j = Set.Icc ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m) by rfl, Real.volume_Icc]
      congr 1
      ring
    change (∏ i : (Fin m × Bool) ⊕ Fin N, volume (cells i)) = _
    rw [Fintype.prod_sum_type]
    simp only [cells, Sum.elim_inl, Sum.elim_inr, hcell, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, one_pow, mul_one, L]
    exact (ENNReal.ofReal_pow (by positivity) (m * 2)).symm
  let w (a : I → ℝ) := ENNReal.ofReal (∏ i : I, ∏ j ∈ Finset.univ.filter (· ≠ i),
    (δ / min (max (δ / 2) |a i - a j|) δ) ^ b)
  have hw (a : I → ℝ) : 1 ≤ w a := by
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Finset.one_le_prod
    intro i _
    apply Finset.one_le_prod
    intro j _
    apply Real.one_le_rpow _ hb.le
    exact (one_le_div (lt_min (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hδ)).2
      (min_le_right _ _)
  have hup := bound I δ (δ / 2) (by positivity) (by linarith) hδ₁
  change (∫⁻ a in S, w a) ≤ ENNReal.ofReal
    (C ^ Fintype.card I * δ ^ (k * (Fintype.card I : ℝ))) at hup
  apply lt_irrefl (ENNReal.ofReal L)
  calc
    ENNReal.ofReal L = volume P := hvol.symm
    _ ≤ volume S := measure_mono hPS
    _ = ∫⁻ _ in S, (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ a in S, w a := lintegral_mono hw
    _ ≤ ENNReal.ofReal (C ^ Fintype.card I * δ ^ (k * (Fintype.card I : ℝ))) := hup
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m * 2 + N)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_mul hδ.le, Real.rpow_natCast, ← mul_pow,
        show Fintype.card I = m * 2 + N by simp [I, Fintype.card_prod]]
      exact pow_le_pow_left₀ (by positivity) hsmall _
    _ < ENNReal.ofReal L := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hN
