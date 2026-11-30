import OMAStatements.S_mo_225408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · intro hd S hs ⟨g, hg⟩
    apply top_unique
    intro x _
    apply closure_minimal _ hs (hd x)
    rintro _ ⟨a, rfl⟩
    rw [← hg]
    exact (g a).property
  · intro h
    let S := f.toAlgHom.range.topologicalClosure
    have hf (a : A) : f a ∈ S :=
      f.toAlgHom.range.le_topologicalClosure ⟨a, rfl⟩
    have hs := h S f.toAlgHom.range.isClosed_topologicalClosure
      ⟨f.codRestrict S hf, by ext a; rfl⟩
    intro x
    have hx : x ∈ S := by rw [hs]; trivial
    exact hx
