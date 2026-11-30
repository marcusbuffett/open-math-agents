import OMAStatements.S_mo_481209

open OMA.S_mo_481209
open scoped BigOperators

private theorem high_sub_low {n : ℕ} (π : Fin n → ℝ) (i j : Fin n) :
    high π i j - low π i j = π i - π j := by
  rcases le_total (π i) (π j) with h | h
  · simp [high, low, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  · simp [high, low, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]

private theorem rate_mass {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (j : Fin n) :
    (∑ i, high π i j * rate π r t i j) = ∑ i, low π i j * rate π r t i j := by
  by_cases h : 0 < highMass π r j ∧ 0 < lowMass π r j
  · have hp : (∑ i, high π i j * rate π r t i j) =
        t j / highMass π r j * highMass π r j := by
      rw [highMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : π j < π i
      · rw [rate, if_neg (ne_of_gt hi), if_pos h, if_pos hi]
        unfold highMass
        ring
      · simp [high, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    have hm : (∑ i, low π i j * rate π r t i j) =
        t j / lowMass π r j * lowMass π r j := by
      rw [lowMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : π i < π j
      · rw [rate, if_neg (ne_of_lt hi), if_pos h, if_neg (not_lt_of_gt hi)]
        unfold lowMass
        ring
      · simp [low, max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    rw [hp, hm, div_mul_cancel₀ _ h.1.ne', div_mul_cancel₀ _ h.2.ne']
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : π i = π j
    · simp [high, low, hi]
    · simp [rate, hi, h]

private theorem weighted_gap {n : ℕ} (π : Fin n → ℝ)
    (v : Fin n → ℝ) (j : Fin n) :
    (∑ i, (π i - π j) * v i) = (∑ i, π i * v i) - π j * ∑ i, v i := by
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem column_sum {n : ℕ} (π : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (j : Fin n) :
    ∑ i, parametrized π r t i j = 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have h : (∑ i ∈ Finset.univ.erase j, parametrized π r t i j) =
      ∑ i ∈ Finset.univ.erase j, rate π r t i j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [parametrized, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h, parametrized, if_pos rfl, add_neg_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_481209.main := by
  classical
  intro n π _ _
  constructor
  · intro r t hr ht
    refine ⟨?_, column_sum π r t, ?_⟩
    · intro i j hij
      rw [parametrized, if_neg hij, rate]
      split
      · exact hr i j
      split
      next h =>
        split
        · exact mul_nonneg (div_nonneg (ht j) h.1.le) (hr i j)
        · exact mul_nonneg (div_nonneg (ht j) h.2.le) (hr i j)
      · exact le_rfl
    · intro j
      have hgap : (∑ i, (π i - π j) * parametrized π r t i j) =
          ∑ i, (π i - π j) * rate π r t i j := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j
        · simp [h]
        · simp [parametrized, h]
      rw [weighted_gap, column_sum, mul_zero, sub_zero] at hgap
      rw [hgap]
      simpa only [← high_sub_low π, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        using rate_mass π r t j
  · intro K hK
    let r : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else K i j
    have hr : ∀ i j, 0 ≤ r i j := by
      intro i j
      by_cases h : i = j
      · simp [r, h]
      · simpa [r, h] using hK.1 i j h
    let t := highMass π r
    have ht (j : Fin n) : 0 ≤ t j :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hr i j)
    have hb (j : Fin n) : highMass π r j = lowMass π r j := by
      apply sub_eq_zero.mp
      unfold highMass lowMass
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_mul, high_sub_low]
      have he : (∑ i, (π i - π j) * r i j) = ∑ i, (π i - π j) * K i j := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp [r, h]
      rw [he, weighted_gap, hK.2.1, hK.2.2]
      ring
    have hrate (i j : Fin n) (hij : i ≠ j) : rate π r t i j = K i j := by
      by_cases he : π i = π j
      · simp [rate, he, r, hij]
      by_cases hpos : 0 < highMass π r j
      · have hneg : 0 < lowMass π r j := hb j ▸ hpos
        rw [rate, if_neg he, if_pos ⟨hpos, hneg⟩]
        split <;> simp [t, hb j, hneg.ne', r, hij]
      · have hp : highMass π r j = 0 := le_antisymm (le_of_not_gt hpos) (ht j)
        have hn : lowMass π r j = 0 := (hb j).symm.trans hp
        have hz : r i j = 0 := by
          by_contra hne
          have hrp := lt_of_le_of_ne (hr i j) (Ne.symm hne)
          rcases lt_or_gt_of_ne he with hl | hl
          · have hm : low π i j * r i j ≤ lowMass π r j :=
              Finset.single_le_sum (f := fun a => low π a j * r a j)
                (fun a _ => mul_nonneg (le_max_right _ _) (hr a j))
                (Finset.mem_univ i)
            rw [hn] at hm
            exact (not_lt_of_ge hm) (mul_pos (lt_of_lt_of_le (sub_pos.mpr hl) (le_max_left _ _)) hrp)
          · have hm : high π i j * r i j ≤ highMass π r j :=
              Finset.single_le_sum (f := fun a => high π a j * r a j)
                (fun a _ => mul_nonneg (le_max_right _ _) (hr a j))
                (Finset.mem_univ i)
            rw [hp] at hm
            exact (not_lt_of_ge hm) (mul_pos (lt_of_lt_of_le (sub_pos.mpr hl) (le_max_left _ _)) hrp)
        rw [rate, if_neg he, if_neg (fun hh => hpos hh.1)]
        simpa [r, hij] using hz.symm
    refine ⟨r, t, hr, ht, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst i
      rw [parametrized, if_pos rfl]
      have hKj := hK.2.1 j
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hKj
      rw [Finset.sum_congr rfl (fun k hk => hrate k j (Finset.ne_of_mem_erase hk))]
      linarith
    · rw [parametrized, if_neg hij, hrate i j hij]
