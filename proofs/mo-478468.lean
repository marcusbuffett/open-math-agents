import OMAStatements.S_mo_478468

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_478468.main := by
  classical
  intro X _ 𝓘 hEmpty hMeasurable _hSubset hUnion
  constructor
  · rintro ⟨ν, hν, hNull⟩
    exact ⟨ν, hν, 0, zero_lt_one, fun s hs => le_of_eq (hNull s hs)⟩
  · rintro ⟨μ, hμ, c, hc, hBound⟩
    let S := μ '' 𝓘
    obtain ⟨u, _, hu, hIn⟩ := exists_seq_tendsto_sSup
      (show S.Nonempty from ⟨μ ∅, ∅, hEmpty, rfl⟩) (OrderTop.bddAbove S)
    choose s hs hμs using hIn
    let U := ⋃ n, s n
    have hU : U ∈ 𝓘 := hUnion s hs
    have hUm := hMeasurable U hU
    have hSup : sSup S ≤ μ U := by
      apply le_of_tendsto' hu
      intro n
      rw [← hμs n]
      exact measure_mono (subset_iUnion s n)
    have hMax (t : Set X) (ht : t ∈ 𝓘) : μ t ≤ μ U :=
      (le_sSup (show μ t ∈ S from ⟨t, ht, rfl⟩)).trans hSup
    have hNull (t : Set X) (ht : t ∈ 𝓘) : μ (t ∩ Uᶜ) = 0 := by
      have hJoin : U ∪ t ∈ 𝓘 := by
        let v : ℕ → Set X := fun n => if n = 0 then U else t
        have hv (n : ℕ) : v n ∈ 𝓘 := by
          by_cases hn : n = 0 <;> simp [v, hn, hU, ht]
        have hvEq : (⋃ n, v n) = U ∪ t := by
          ext x
          simp only [mem_iUnion, mem_union, v]
          constructor
          · rintro ⟨n, hn⟩
            by_cases hz : n = 0
            · exact Or.inl (by simpa [hz] using hn)
            · exact Or.inr (by simpa [hz] using hn)
          · rintro (hx | hx)
            · exact ⟨0, by simpa using hx⟩
            · exact ⟨1, by simpa using hx⟩
        exact hvEq ▸ hUnion v hv
      have heq : U ∪ t = U ∪ (t ∩ Uᶜ) := by
        ext x
        simp only [mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have hd : Disjoint U (t ∩ Uᶜ) :=
        disjoint_compl_right.mono_right inter_subset_right
      have hLe := hMax (U ∪ t) hJoin
      rw [heq, measure_union hd ((hMeasurable t ht).inter hUm.compl)] at hLe
      have hFin : μ U ≠ ∞ := measure_ne_top μ U
      exact le_antisymm
        ((ENNReal.add_le_add_iff_left hFin).mp (by simpa using hLe)) (zero_le)
    have hPos : μ Uᶜ ≠ 0 := by
      intro hz
      have hEq := measure_add_measure_compl (μ := μ) hUm
      rw [hz, add_zero, measure_univ] at hEq
      exact (not_lt_of_ge (hEq ▸ hBound U hU)) hc
    let ν : Measure X := (μ Uᶜ)⁻¹ • μ.restrict Uᶜ
    refine ⟨ν, ⟨?_⟩, ?_⟩
    · rw [show ν univ = (μ Uᶜ)⁻¹ * μ Uᶜ by simp [ν, Measure.smul_apply]]
      exact ENNReal.inv_mul_cancel hPos (measure_ne_top _ _)
    · intro t ht
      simp [ν, Measure.smul_apply, Measure.restrict_apply (hMeasurable t ht), hNull t ht]
