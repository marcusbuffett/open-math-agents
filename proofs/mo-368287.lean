import OMAStatements.S_mo_368287

open scoped BigOperators
open Submodule Module

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  intro n N v u c hc V U W cost
  classical
  constructor
  · intro S
    constructor
    · intro h
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem U (W S)).mpr h)]
    · intro h
      have he : W S = W S ⊔ (ℝ ∙ U) := Submodule.eq_of_le_of_finrank_le le_sup_left h.le
      rw [he]
      exact (show (ℝ ∙ U) ≤ W S ⊔ (ℝ ∙ U) from le_sup_right)
        (Submodule.mem_span_singleton_self U)
  · constructor
    · intro hu
      let eligible := Finset.univ.filter (fun S : Finset (Fin N) => U ∈ W S)
      obtain ⟨S, hS, hmin⟩ :=
        Finset.exists_min_image eligible cost ⟨Finset.univ, by simp [eligible, hu]⟩
      have hUS : U ∈ W S := (Finset.mem_filter.mp hS).2
      have hi : LinearIndepOn ℝ V (S : Set (Fin N)) := by
        rw [linearIndepOn_iff_notMem_span]
        intro i hi hdep
        have him : i ∈ S := hi
        have hs : (↑(S.erase i) : Set (Fin N)) = (S : Set (Fin N)) \ {i} := by ext; simp
        have hW : W S ≤ W (S.erase i) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          by_cases e : j = i
          · subst j
            change V i ∈ span ℝ (V '' (↑(S.erase i) : Set (Fin N)))
            rw [hs]
            exact hdep
          · exact Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨e, hj⟩, rfl⟩
        have hcost := hmin (S.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW hUS⟩)
        have hsplit : cost (S.erase i) + c i = cost S := Finset.sum_erase_add _ _ him
        have := hc i
        omega
      have hcard : S.card ≤ n := by
        have hle := hi.linearIndependent.fintype_card_le_finrank
        simpa [Module.finrank_pi] using hle
      exact ⟨S, hcard, hUS, fun T hT => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
    · rintro ⟨S, _, hS, _⟩
      exact Submodule.span_mono (Set.image_mono (by simp)) hS
