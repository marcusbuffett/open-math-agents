import OMAStatements.S_mo_309299

open OMA.S_mo_309299
open scoped BigOperators

open Set
open scoped ENNReal

private theorem walkCost_join {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V)
    (p q : List V) :
    walkCost w x z (p ++ y :: q) = walkCost w x y p + walkCost w y z q := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append, walkCost, ih, add_assoc]

private theorem shortest_triangle {V : Type*} (w : V → V → ℝ≥0∞) (x y z : V) :
    shortest w x z ≤ shortest w x y + shortest w y z := by
  apply ENNReal.le_iInf_add_iInf
  intro p q
  rw [← walkCost_join w x y z p q]
  exact iInf_le _ (p ++ y :: q)

theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  intro V _ w S _ _ hfinite x y
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hfinite x y
    exact (iInf_le _ p).trans_lt hp
  · exact iInf_le _ []
  · apply le_iInf
    intro p
    induction p generalizing x with
    | nil => exact le_rfl
    | cons z p ih =>
      exact (shortest_triangle w x z y).trans (add_le_add le_rfl (ih z))
