import OMAStatements.S_mo_504534

open OMA.S_mo_504534
open scoped BigOperators

open Set Filter Metric

theorem OMA.solution : type_of% @OMA.S_mo_504534.main := by
  refine ⟨0, 1, zero_lt_one, ?_⟩
  have hbase : frontier (Ioo (0 : ℝ) 1) = {0, 1} := frontier_Ioo zero_lt_one
  have hcard : (frontier (Ioo (0 : ℝ) 1)).ncard = 2 := by
    rw [hbase]
    simp [Set.ncard_pair (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hsmall (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
      {x ∈ Ioo (0 : ℝ) 1 | 0 < infDist x (frontier (Ioo (0 : ℝ) 1)) ∧
        infDist x (frontier (Ioo (0 : ℝ) 1)) < r} = Ioo 0 r ∪ Ioo (1 - r) 1 := by
    rw [hbase, show ({0, 1} : Set ℝ) = {0} ∪ {1} by ext; simp [or_comm]]
    have hinf (x : ℝ) : infDist x ({0} ∪ {1}) = min (dist x 0) (dist x 1) := by
      change (infEDist x ({0} ∪ {1})).toReal = _
      rw [infEDist_union, infEDist_singleton, infEDist_singleton]
      exact ENNReal.toReal_min (edist_ne_top _ _) (edist_ne_top _ _)
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, mem_union, hinf, Real.dist_eq, sub_zero,
      lt_min_iff, min_lt_iff]
    constructor
    · rintro ⟨⟨hx, hx'⟩, _, h | h⟩
      · rw [abs_of_pos hx] at h
        exact Or.inl ⟨hx, h⟩
      · rw [abs_of_neg (sub_neg.mpr hx')] at h
        exact Or.inr ⟨by linarith, hx'⟩
    · rintro (⟨hx, h⟩ | ⟨h, hx'⟩)
      · have hx' : x < 1 := by linarith
        rw [abs_of_pos hx, abs_of_neg (sub_neg.mpr hx')]
        exact ⟨⟨hx, hx'⟩, ⟨hx, by linarith⟩, Or.inl h⟩
      · have hx : 0 < x := by linarith
        rw [abs_of_pos hx, abs_of_neg (sub_neg.mpr hx')]
        exact ⟨⟨hx, hx'⟩, ⟨hx, by linarith⟩, Or.inr (by linarith)⟩
  have hend (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
      frontier (Ioo 0 r ∪ Ioo (1 - r) 1) = {0, r, 1 - r, 1} := by
    rw [frontier, (isOpen_Ioo.union isOpen_Ioo).interior_eq, closure_union,
      closure_Ioo hr.ne, closure_Ioo (by linarith : 1 - r ≠ 1)]
    ext x
    simp only [Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hn⟩
      · by_cases h0 : x = 0
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by
            by_contra hxr
            exact hn (Or.inl ⟨lt_of_le_of_ne h.1 (Ne.symm h0), lt_of_le_of_ne h.2 hxr⟩)))
      · by_cases h1 : x = 1
        · exact Or.inr (Or.inr (Or.inr h1))
        · exact Or.inr (Or.inr (Or.inl (by
            by_contra hxr
            exact hn (Or.inr ⟨lt_of_le_of_ne h.1 (Ne.symm hxr), lt_of_le_of_ne h.2 h1⟩))))
    · rintro (rfl | rfl | rfl | rfl) <;> constructor
      · exact Or.inl ⟨le_rfl, hr.le⟩
      · rintro (h | h) <;> linarith
      · exact Or.inl ⟨hr.le, le_rfl⟩
      · rintro (h | h) <;> linarith
      · exact Or.inr ⟨le_rfl, by linarith⟩
      · rintro (h | h) <;> linarith
      · exact Or.inr ⟨by linarith, le_rfl⟩
      · rintro (h | h) <;> linarith
  have hevent :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hconst :
      ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        (frontier {x ∈ Ioo (0 : ℝ) 1 | 0 < infDist x (frontier (Ioo (0 : ℝ) 1)) ∧
          infDist x (frontier (Ioo (0 : ℝ) 1)) < r}).ncard = 4 := by
    filter_upwards [hevent] with r ⟨hr, hr'⟩
    rw [hsmall r hr hr', hend r hr hr']
    have h0r : (0 : ℝ) ≠ r := by linarith
    have h0s : (0 : ℝ) ≠ 1 - r := by linarith
    have hrs : r ≠ 1 - r := by linarith
    have hr1 : r ≠ 1 := by linarith
    have hs1 : 1 - r ≠ 1 := by linarith
    simp [Set.ncard_insert_of_notMem, Set.mem_insert_iff, h0r, h0s, hrs, hr1, hs1]
  intro hlim
  have hlim' : Tendsto
      (fun r : ℝ ↦ ((frontier {x ∈ Ioo (0 : ℝ) 1 |
        0 < infDist x (frontier (Ioo (0 : ℝ) 1)) ∧
        infDist x (frontier (Ioo (0 : ℝ) 1)) < r}).ncard : ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (4 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hconst] with r hr
    exact_mod_cast hr.symm
  rw [hcard] at hlim
  have := tendsto_nhds_unique hlim hlim'
  norm_num at this
