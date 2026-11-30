import OMAStatements.S_mo_472465
import Mathlib

open OMA.S_mo_472465

theorem OMA.solution : type_of% @OMA.S_mo_472465.main := by
  classical
  intro I S _ _ _ _ A B m k hA hB
  constructor
  · rintro ⟨x, hx⟩
    choose i j hi hj using hx
    let cell (v : (c : Fin m) × Fin (k c)) := (i v.1 v.2, j v.1 v.2)
    refine ⟨cell, fun c => (hi c).1, fun c => (hj c).1, ?_⟩
    intro p
    let lift (v : {v // cell v = p}) : ↥(A p.1 ∩ B p.2) := by
      rcases v with ⟨⟨c, d⟩, hv⟩
      refine ⟨x ⟨c, d⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [← congrArg Prod.fst hv]
        exact (hi c).2 d
      · rw [← congrArg Prod.snd hv]
        exact (hj c).2 d
    change Fintype.card {v // cell v = p} ≤ (A p.1 ∩ B p.2).card
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective lift
      (fun _ _ he => Subtype.ext (x.injective (congrArg Subtype.val he)))
  · rintro ⟨cell, hi, hj, hcap⟩
    have hcount (p : I × I) :
        Fintype.card {v // cell v = p} ≤ Fintype.card ↥(A p.1 ∩ B p.2) := by
      rw [Fintype.card_coe]
      exact hcap p
    let e (p : I × I) : {v // cell v = p} ↪ ↥(A p.1 ∩ B p.2) :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (hcount p))
    let x (v : (c : Fin m) × Fin (k c)) : S := (e (cell v) ⟨v, rfl⟩).val
    have hx (v) : x v ∈ A (cell v).1 ∧ x v ∈ B (cell v).2 :=
      Finset.mem_inter.mp (e (cell v) ⟨v, rfl⟩).property
    have hinj : Function.Injective x := by
      intro v w he
      have hleft : (cell v).1 = (cell w).1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hA hne) (hx v).1 (he.symm ▸ (hx w).1)
      have hright : (cell v).2 = (cell w).2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB hne) (hx v).2 (he.symm ▸ (hx w).2)
      have hcell : cell v = cell w := Prod.ext hleft hright
      have hw (p : I × I) (hp : cell w = p) : (e p ⟨w, hp⟩).val = x w := by
        subst p
        rfl
      exact congrArg Subtype.val
        ((e (cell v)).injective (Subtype.ext (he.trans (hw _ hcell.symm).symm)))
    exact ⟨⟨x, hinj⟩, fun c =>
      ⟨fun d => (cell ⟨c, d⟩).1, fun d => (cell ⟨c, d⟩).2,
        ⟨hi c, fun d => (hx ⟨c, d⟩).1⟩, ⟨hj c, fun d => (hx ⟨c, d⟩).2⟩⟩⟩
