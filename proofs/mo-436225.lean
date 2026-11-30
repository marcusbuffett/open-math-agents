import OMAStatements.S_mo_436225

open MvPolynomial OMA.S_mo_436225
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_436225.main := by
  classical
  intro k _ _ n w _ _
  let R := MvPolynomial (Fin n) k
  let e : Derivations k n ≃ₗ[R] (Fin n → R) :=
    { toFun := fun D i => D (X i)
      invFun := mkDerivation k
      left_inv := fun D => by apply derivation_ext; intro i; simp
      right_inv := fun D => by funext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := (Pi.basisFun R (Fin n)).map e.symm
  have hb (i : Fin n) : b i = pderiv i := by
    apply derivation_ext
    intro j
    rw [pderiv_X]
    change mkDerivation k ((Pi.basisFun R (Fin n)) i) (X j) = _
    simp
  have hsum (x : R) (ds : Fin n → Derivations k n) (s : Finset (Fin n)) :
      (∑ i ∈ s, ds i) x = ∑ i ∈ s, ds i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert, hi, ih, Derivation.add_apply]
  refine ⟨b, hb, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    have he := congrArg (fun D : Derivations k n => D (X i)) ((hb i).symm.trans hi)
    change pderiv i (X i : R) = euler w (X i : R) at he
    simp [euler, hsum, Derivation.smul_apply] at he
    have hz := congrArg (eval fun _ : Fin n => (0 : k)) he
    simp at hz
  · intro m r
    simp only [euler, hsum, Derivation.smul_apply, smul_eq_mul]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc, X_mul_pderiv_monomial, mul_smul]
