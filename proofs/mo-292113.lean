import OMAStatements.S_mo_292113

open Set MeasureTheory OMA.S_mo_292113
open scoped ENNReal BigOperators

private theorem cut_measurable (n : ℕ) (s : ℝ) (x : Fin n → ℝ) :
    MeasurableSet (cut n s x) := by
  apply MeasurableSet.inter
  · change MeasurableSet {z : Fin n → ℝ | ∀ i, z i ∈ Icc (0 : ℝ) 1}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc
  · change MeasurableSet {z : Fin n → ℝ | ∑ i, (z i - x i) ^ 2 ≤ s}
    exact measurableSet_le (by fun_prop) measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  constructor
  · intro s x
    by_cases hs : 0 ≤ s
    · have h : cut 0 s x = univ := by ext z; simp [cut, hs]
      simp [cutVolume, h, hs, Measure.volume_pi_eq_dirac x]
    · have h : cut 0 s x = ∅ := by ext z; simp [cut, hs]
      simp [cutVolume, h, hs]
  · intro n s x
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let R := e.symm ⁻¹' cut (n + 1) s x
    have hR : MeasurableSet R := e.symm.measurable (cut_measurable _ _ _)
    have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) R = cutVolume (n + 1) s x := by
      dsimp [R, cutVolume]
      exact (volume_preserving_piFinSuccAbove _ 0).symm.measure_preimage
        (cut_measurable _ _ _).nullMeasurableSet
    have hs (t : ℝ) : (volume : Measure (Fin n → ℝ)) (Prod.mk t ⁻¹' R) =
        (Icc (0 : ℝ) 1).indicator
          (fun u => cutVolume n (s - (u - x 0) ^ 2) (Fin.tail x)) t := by
      have hu (z : Fin n → ℝ) :
          z ∈ Prod.mk t ⁻¹' R ↔ t ∈ Icc (0 : ℝ) 1 ∧
            z ∈ cut n (s - (t - x 0) ^ 2) (Fin.tail x) := by
        change Fin.insertNth 0 t z ∈ cut (n + 1) s x ↔ _
        simp only [Fin.insertNth_zero', cut, Set.mem_ofPred_eq, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.tail_def]
        constructor
        · rintro ⟨⟨ht,hz⟩,hs⟩
          exact ⟨ht,hz,by linarith⟩
        · rintro ⟨ht,hz,hs⟩
          exact ⟨⟨ht,hz⟩,by linarith⟩
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · have he : Prod.mk t ⁻¹' R = cut n (s - (t - x 0) ^ 2) (Fin.tail x) := by
          ext z
          simp [hu, ht]
        simp [he, ht, cutVolume]
      · have he : Prod.mk t ⁻¹' R = ∅ := by ext z; simp [hu, ht]
        simp [he, ht]
    rw [← hvol]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) R = _
    rw [Measure.prod_apply hR]
    simp_rw [hs]
    exact lintegral_indicator measurableSet_Icc _
