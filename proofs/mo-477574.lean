import OMAStatements.S_mo_477574


open MeasureTheory ProbabilityTheory OMA.S_mo_477574
open scoped ENNReal

private def partner (b : Bool) : Fin 4 → Fin 4 :=
  if b then ![1, 0, 3, 2] else ![2, 3, 0, 1]

private theorem partner_twice : ∀ b v, partner b (partner b v) = v := by decide
private theorem partner_ne : ∀ b v, partner b v ≠ v := by decide

private def matching (b : Bool) : SimpleGraph (Fin 4) where
  Adj u v := partner b u = v
  symm := ⟨by
    intro u v h
    rw [← h, partner_twice]⟩
  loopless := ⟨partner_ne b⟩

private theorem degree_matching (b : Bool) (v : Fin 4) : graphDegree (matching b) v = 1 := by
  unfold graphDegree
  haveI : Unique ((matching b).neighborSet v) :=
    ⟨⟨⟨partner b v, rfl⟩⟩, fun x => Subtype.ext (Eq.symm (show partner b v = x.val from x.property))⟩
  simp

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  let U := PMF.uniformOfFintype Bool
  let P := U.map matching
  refine ⟨P, ?_, ?_⟩
  · refine ⟨matching true, matching false, ?_, ?_, ?_⟩
    · intro h
      have ht : (matching true).Adj 0 1 := rfl
      have hf : (matching false).Adj 0 1 := h ▸ ht
      change (2 : Fin 4) = 1 at hf
      contradiction
    · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨true, PMF.mem_support_uniformOfFintype _, rfl⟩
    · exact (PMF.mem_support_map_iff _ _ _).mpr ⟨false, PMF.mem_support_uniformOfFintype _, rfl⟩
  · intro v
    have hp : P.map (graphDegree · v) = PMF.pure 1 := by
      change (U.map matching).map (graphDegree · v) = PMF.pure 1
      rw [PMF.map_comp]
      convert PMF.map_const (p := U) 1 using 2
      funext b
      exact degree_matching b v
    refine ⟨hp, ?_⟩
    rw [hp, PMF.pure_apply_self]
    have he : Real.exp 1 > 2 := by
      have h := Real.add_one_lt_exp (x := 1) (by norm_num)
      linarith
    have hsmall : Real.exp (-1) < (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_lt_div_iff_of_pos_left zero_lt_one (Real.exp_pos 1) (by norm_num)).mpr he
    have hm : poissonMeasure 1 {1} < (1 / 2 : ℝ≥0∞) := by
      rw [poissonMeasure_singleton]
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hsmall
    calc
      _ < (1 / 2 : ℝ≥0∞) + 1 / 2 := ENNReal.add_lt_add_right (by norm_num) hm
      _ = 1 := ENNReal.add_halves 1
