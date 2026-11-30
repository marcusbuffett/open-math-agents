import OMAStatements.S_mo_481252
import Mathlib

open OMA.S_mo_481252

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_481252.main := by
  constructor
  · intro X Y f
    change Dense (Set.range f) ↔ _
    rw [dense_iff_inter_open]
    constructor
    · intro h U g _ hU
      rw [← not_isEmpty_iff, Scheme.isEmpty_pullback_iff, Set.not_disjoint_iff_nonempty_inter]
      obtain ⟨u⟩ := hU
      simpa only [Set.inter_comm] using
        h (Set.range g) g.isOpenMap.isOpen_range ⟨g u, u, rfl⟩
    · intro h S hS hn
      let V : Y.Opens := ⟨S, hS⟩
      have hV : Nonempty V := by
        obtain ⟨y, hy⟩ := hn
        exact ⟨⟨y, hy⟩⟩
      have hp := h _ V.ι hV
      rw [← not_isEmpty_iff, Scheme.isEmpty_pullback_iff, Set.not_disjoint_iff_nonempty_inter,
        Scheme.Opens.range_ι] at hp
      obtain ⟨y, h₁, h₂⟩ := hp
      exact ⟨y, h₂, h₁⟩
  · intro C D A _ _ _ K G _ _ P Q hQ
    exact Functor.whiskerLeft_obj_map_bijective_of_isCoverDense K G P Q hQ
