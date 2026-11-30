import OMAStatements.S_mo_408912
import Mathlib

open OMA.S_mo_408912

theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  classical
  intro A _ _
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s => ∃ c : SumCode A, c.eval = s
      measurableSet_empty := ⟨.openSet ∅ isOpen_empty, rfl⟩
      measurableSet_compl := by
        rintro s ⟨c, rfl⟩
        exact ⟨.complement c, rfl⟩
      measurableSet_iUnion := by
        intro f hf
        choose c hc using hf
        exact ⟨.union c, by simp only [SumCode.eval, hc]⟩ }
  refine ⟨m, fun _ => Iff.rfl, ⟨fun s hs => ⟨.openSet s hs, rfl⟩, ?_⟩, ?_⟩
  · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨.add c d, rfl⟩
  · rintro n hn _ ⟨c, rfl⟩
    let _ : MeasurableSpace A := n
    change MeasurableSet c.eval
    induction c with
    | openSet s hs => exact hn.1 s hs
    | complement c ih => exact ih.compl
    | union c ih => exact MeasurableSet.iUnion ih
    | add c d hc hd => exact hn.2 _ _ hc hd
