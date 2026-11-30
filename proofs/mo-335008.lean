import OMAStatements.S_mo_335008
import Mathlib

open OMA.S_mo_335008

private def stages (i : Index) : Set Bool :=
  {b | b = false ∨ (ofLex i).1 = 1}

private def exampleDiagram : Diagram where
  stage := stages
  pointed _ := Or.inl rfl
  inclusion := by
    intro i j hij b hb
    rcases hb with h | hi
    · exact Or.inl h
    · have hle : (ofLex i).1 ≤ (ofLex j).1 :=
        (Prod.Lex.toLex_le_toLex'.mp hij).1
      exact Or.inr (le_antisymm (Fin.le_last _) (hi ▸ hle))
  factorsAtSuccessor := fun _ _ hb => hb

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨exampleDiagram, fun h => ?_⟩
  let v : Vertex exampleDiagram := ⟨toLex (1, 0), ⟨true, Or.inr rfl⟩⟩
  let point : Quot (Transition exampleDiagram) → Bool :=
    Quot.lift (fun x => x.2.val) (fun _ _ h => h.2)
  obtain ⟨x, hx⟩ := h (Quot.mk _ v)
  have hxv : x.val = true := congrArg point hx
  have hxf : x.val = false := by
    have h := x.property
    change x.val = false ∨ (0 : Fin 2) = 1 at h
    exact h.resolve_right (by decide)
  rw [hxf] at hxv
  contradiction
