import OMAStatements.S_mo_463775

open OMA.S_mo_463775
open scoped BigOperators

private theorem square_single {R : Type*} [Ring R] (r s : R) (a b : ℤ) :
    square (AddMonoidAlgebra.single r a) (AddMonoidAlgebra.single s b) =
      AddMonoidAlgebra.single (r * s) (a * b) := by
  change AddMonoidAlgebra.ofCoeff
    (MonoidAlgebra.single r a * MonoidAlgebra.single s b).coeff = _
  rw [MonoidAlgebra.single_mul_single]
  rfl

private theorem square_add_left {R : Type*} [Ring R] (x y z : AddMonoidAlgebra ℤ R) :
    square (x + y) z = square x z + square y z := by
  change AddMonoidAlgebra.ofCoeff
    (((MonoidAlgebra.ofCoeff x.coeff + MonoidAlgebra.ofCoeff y.coeff) *
      MonoidAlgebra.ofCoeff z.coeff : MonoidAlgebra ℤ R).coeff) = _
  rw [add_mul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  constructor
  · intro R _ r s t
    dsimp
    simp only [AddMonoidAlgebra.single_mul_single, square_single, one_mul, mul_add, add_mul]
    exact ⟨trivial, trivial⟩
  · let e : ℤ → AddMonoidAlgebra ℤ ℤ := fun a => AddMonoidAlgebra.single a 1
    refine ⟨e 0 + e 1, e 1, e 1, ?_⟩
    intro h
    have hc := congrArg (fun x : AddMonoidAlgebra ℤ ℤ => x.coeff 1) h
    simp only [e, square_add_left, square_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, add_mul, mul_add] at hc
    norm_num [Finsupp.single_apply] at hc
