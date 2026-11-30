import OMAStatements.S_mo_34936
import Mathlib

open OMA.S_mo_34936
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  classical
  intro A _ d
  let pack (w : Words A d) : Σ n : Fin (d+1), List.Vector A n.val :=
    ⟨⟨w.val.length, by have := w.property; omega⟩, ⟨w.val, rfl⟩⟩
  have hinj : Function.Injective pack := by
    intro u v h
    exact Subtype.ext (congrArg (fun q : Σ n : Fin (d+1), List.Vector A n.val ↦ q.2.val) h)
  let _ : Finite (Words A d) := Finite.of_injective pack hinj
  let _ : Fintype (Words A d) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a b
    ext u v
    simp only [Matrix.mul_apply, shift, List.append_assoc]
    by_cases h : (b ++ v.val).length ≤ d
    · let w : Words A d := ⟨b ++ v.val, h⟩
      rw [Finset.sum_eq_single w]
      · simp [w]
      · intro t _ ht
        have hn : t.val ≠ b ++ v.val := fun e ↦ ht (Subtype.ext e)
        simp [hn]
      · simp
    · have hb (t : Words A d) : t.val ≠ b ++ v.val := by
        intro e
        exact h (e ▸ t.property)
      have hu : u.val ≠ a ++ (b ++ v.val) := by
        intro e
        have hu := u.property
        rw [e, List.length_append] at hu
        omega
      simp [hb, hu]
  · rw [Fintype.linearIndependent_iff]
    intro c hc w
    let empty : Words A d := ⟨[], Nat.zero_le _⟩
    have e := congrArg (fun m : Matrix (Words A d) (Words A d) ℂ ↦ m w empty) hc
    change (∑ i, c i • (shift i.val : Matrix (Words A d) (Words A d) ℂ)) w empty = 0 at e
    rw [Matrix.sum_apply] at e
    rw [Finset.sum_eq_single w] at e
    · change c w * (shift w.val : Matrix (Words A d) (Words A d) ℂ) w empty = 0 at e
      simpa [shift, empty] using e
    · intro i _ hi
      have hne : w.val ≠ i.val := fun he ↦ hi (Subtype.ext he.symm)
      change c i * (shift i.val : Matrix (Words A d) (Words A d) ℂ) w empty = 0
      simp [shift, empty, hne]
    · simp
