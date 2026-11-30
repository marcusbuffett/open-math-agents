import OMAStatements.S_mo_293640

open OMA.S_mo_293640
open scoped MonoidAlgebra

private noncomputable def coactTranslate (g : G) : Module.End ℚ (G → ℚ) where
  toFun a h := a (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def translateOpposite : G →* (Module.End ℚ (G → ℚ))ᵐᵒᵖ where
  toFun g := MulOpposite.op (coactTranslate g)
  map_one' := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro a
    funext h
    change a (1 * h) = a h
    rw [one_mul]
  map_mul' g k := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro a
    funext h
    change a ((g * k) * h) = a (g * (k * h))
    rw [mul_assoc]

private theorem lift_eq_contraction (f : ℚ[G]) (a : G → ℚ) (h : G) :
    (MonoidAlgebra.lift ℚ _ G translateOpposite f).unop a h = contraction f a h := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp [contraction]
  | add f g hf hg =>
    rw [map_add]
    change (MonoidAlgebra.lift ℚ _ G translateOpposite f).unop a h +
      (MonoidAlgebra.lift ℚ _ G translateOpposite g).unop a h = _
    rw [hf, hg]
    simp only [contraction, MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index] <;> simp [add_mul]
  | single g c =>
    rw [MonoidAlgebra.lift_single]
    simp [contraction, translateOpposite, coactTranslate]

theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  constructor
  · intro f g a
    funext h
    rw [← lift_eq_contraction, map_mul]
    change (MonoidAlgebra.lift ℚ _ G translateOpposite g).unop
      ((MonoidAlgebra.lift ℚ _ G translateOpposite f).unop a) h = _
    rw [lift_eq_contraction]
    congr 2
    funext k
    exact lift_eq_contraction f a k
  · classical
    let p : G := Equiv.swap 0 1
    let q : G := Equiv.swap 1 2
    let a (x : G) : ℚ := if x = p * q then 1 else 0
    have hne : q * p ≠ p * q := by decide
    refine ⟨MonoidAlgebra.single p 1, MonoidAlgebra.single q 1, a, ?_⟩
    intro h
    have he := congrFun h 1
    simp [contraction, a, hne] at he
