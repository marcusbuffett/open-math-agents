import OMAStatements.S_mo_472837
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro h
    have ha := h.compl.analyticSet
    rw [AnalyticSet] at ha
    rcases ha with hempty | ⟨f, hf, hrange⟩
    · exact ⟨∅, isClosed_empty, by rw [image_empty, hempty]⟩
    · refine ⟨{p | p.1 = f p.2},
        isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
      rw [← hrange]
      ext x
      constructor
      · rintro ⟨⟨y, u⟩, h, rfl⟩
        exact ⟨u, h.symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(f u, u), rfl, rfl⟩
  · rintro ⟨C, hC, heq⟩
    apply (hB.analyticSet.image_of_continuous continuous_fst).measurableSet_of_compl
    rw [← heq]
    exact hC.measurableSet.analyticSet.image_of_continuous continuous_fst
