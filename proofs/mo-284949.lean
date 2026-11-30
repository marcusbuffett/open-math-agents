import OMAStatements.S_mo_284949

open OMA.S_mo_284949
open scoped BigOperators

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_284949.main := by
  intro n Ω hΩ
  constructor
  · intro p _ u d hu
    classical
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let s : Set E := ↑p
    have hs : s.Finite := p.finite_toSet
    have hsm : MeasurableSet s := Set.Finite.measurableSet hs
    let v := s.piecewise d u
    refine ⟨v, ?_, ?_, ?_⟩
    · intro t ht
      rw [show v = s.piecewise d u by rfl, Set.piecewise_preimage, Set.ite]
      have hf : (d ⁻¹' t ∩ s).Finite := hs.subset Set.inter_subset_right
      exact (Set.Finite.measurableSet hf).union ((hu ht).inter hsm.compl)
    · have hnot : ∀ᵐ x ∂(volume : Measure E), x ∉ s := by
        rw [ae_iff]
        simp only [not_not]
        change (volume : Measure E) s = 0
        exact hs.measure_zero _
      filter_upwards [ae_restrict_of_ae hnot] with x hx
      exact Set.piecewise_eq_of_notMem _ _ _ hx
    · intro x hx
      exact Set.piecewise_eq_of_mem _ _ _ hx
  · intro u v hu hv h
    exact Measure.eqOn_open_of_ae_eq h hΩ hu hv
