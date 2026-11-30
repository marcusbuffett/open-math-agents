import OMAStatements.S_mo_392924
import Mathlib

open Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_392924.main := by
  intro K _ _ f t y hStab hDistinct
  let L := f.SplittingField
  have : IsGalois K L := isGalois_iff.mpr
    ⟨inferInstanceAs (Algebra.IsSeparable K f.SplittingField),
      Polynomial.SplittingField.instNormal f⟩
  let R := f.rootSet L
  let evaluate : MvPolynomial R K →ₐ[K] L := MvPolynomial.aeval (fun r : R => r.val)
  let E := IntermediateField.adjoin K {evaluate t}
  change evaluate y ∈ E
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro g hg
  let σ : Equiv.Perm R := MulAction.toPerm g
  have heval (u : MvPolynomial R K) : evaluate (MvPolynomial.rename σ u) = g (evaluate u) := by
    change MvPolynomial.aeval _ (MvPolynomial.rename _ u) = _
    rw [MvPolynomial.aeval_rename]
    exact (MvPolynomial.comp_aeval_apply (fun r : R => r.val) g.toAlgHom u).symm
  have ht : g (evaluate t) = evaluate t :=
    (IntermediateField.mem_fixingSubgroup_iff E g).mp hg _
      (IntermediateField.mem_adjoin_simple_self K _)
  have hy := congrArg evaluate (hStab σ (hDistinct σ ((heval t).trans ht)))
  exact (heval y).symm.trans hy
