import OMAStatements.S_mo_200822


open OMA.S_mo_200822
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  dsimp only
  have hp :
      (PMF.uniformOfFinset (colorings m n q) hn).toOuterMeasure {c | agrees d h c} =
        ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ℝ≥0∞) := by
    classical
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext c
    simp
  refine ⟨hp, ?_⟩
  simp only [hp, ENNReal.div_pos_iff]
  have hne (k : ℕ) : (k : ℝ≥0∞) ≠ 0 ↔ 0 < k := by
    exact_mod_cast (Nat.ne_zero_iff_zero_lt (n := k))
  rw [hne, Finset.card_pos]
  simp [colorings, Finset.Nonempty]
