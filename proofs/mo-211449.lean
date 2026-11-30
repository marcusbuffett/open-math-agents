import OMAStatements.S_mo_211449
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  classical
  intro F _ n C K _ _ _ _ _ _ dC dK _ _
  dsimp only
  constructor
  · intro f
    rw [LinearMap.mem_ker]
    change (fun i => (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i)) = 0 ↔ _
    rw [funext_iff]
    simp [sub_eq_zero]
  · have eqRank := (OMA.S_mo_211449.chainMapConstraints dC dK).finrank_range_add_finrank_ker
    rw [Module.finrank_pi_fintype] at eqRank
    simp only [Module.finrank_linearMap] at eqRank
    omega
