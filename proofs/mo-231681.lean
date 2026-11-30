import OMAStatements.S_mo_231681
import Mathlib

open scoped BigOperators
open OMA.S_mo_231681

theorem OMA.solution : type_of% @OMA.S_mo_231681.main := by
  classical
  intro k _ n d
  let S : Set (Fin n × Fin n →₀ ℕ) := {a | BalancedDegree n d (fun i => a i)}
  let e : S ≃ {a : Fin n × Fin n → Fin (d + 1) //
      BalancedDegree n d (fun i => (a i).val)} :=
    { toFun := fun a => ⟨fun i => ⟨a.val i, Nat.lt_succ_of_le (by
          have hi : a.val i ≤ ∑ j, a.val j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact hi.trans_eq a.property.1)⟩, a.property⟩
      invFun := fun a => ⟨Finsupp.equivFunOnFinite.symm (fun i => (a.val i).val), a.property⟩
      left_inv := fun a => Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply a.val)
      right_inv := fun a => Subtype.ext (funext fun i => Fin.ext (by rfl)) }
  have : Finite S := Finite.of_equiv _ e.symm
  let := Fintype.ofFinite S
  change Module.finrank k (MvPolynomial.restrictSupport k S) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport k S), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e
