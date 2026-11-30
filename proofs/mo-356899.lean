import OMAStatements.S_mo_356899

open OMA.S_mo_356899
open scoped BigOperators

private theorem diag_mul_three (x : middlePullback) :
    (3 : ℕ) • x ∈ killedInBaerSum true := by
  have h : reduceThree x.val.1 = reduceThree x.val.2 := x.property
  change reduceThree (3 • x.val.1) = 0 ∧ (3 : ℕ) • x.val.2 = 3 • x.val.1
  have aux : ∀ a b : ZMod 9, reduceThree a = reduceThree b →
      reduceThree (3 • a) = 0 ∧ (3 : ℕ) • b = 3 • a := by decide
  exact aux _ _ h

theorem OMA.solution : type_of% @OMA.S_mo_356899.main := by
  let K := killedInBaerSum true
  let L := killedInBaerSum false
  have hK : (3 : Module.End ℤ (middlePullback ⧸ K)) = 0 := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    change (3 : ℕ) • (Submodule.Quotient.mk x : middlePullback ⧸ K) = 0
    rw [← K.mkQ_apply, ← map_nsmul, K.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact diag_mul_three x
  let x : middlePullback := ⟨(1, 1), rfl⟩
  have hL : (3 : Module.End ℤ (middlePullback ⧸ L)) ≠ 0 := by
    intro h
    have hx := congrArg (fun g : Module.End ℤ (middlePullback ⧸ L) =>
      g (Submodule.Quotient.mk x)) h
    change (3 : ℕ) • (Submodule.Quotient.mk x : middlePullback ⧸ L) = 0 at hx
    rw [← L.mkQ_apply, ← map_nsmul, L.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    have hbad : (3 : ℕ) • (1 : ZMod 9) ≠ -(3 • (1 : ZMod 9)) := by decide
    exact hbad hx.2
  rintro ⟨e⟩
  apply hL
  apply e.injective
  calc
    e 3 = 3 := by simpa only [Nat.cast_ofNat] using map_natCast e 3
    _ = 0 := hK
    _ = e 0 := (map_zero e).symm
