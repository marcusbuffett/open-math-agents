import OMAStatements.S_mo_499664
import Mathlib

private theorem order_aut {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] : Nat.card (K ≃+* K) = Module.finrank (ZMod p) K := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : (K ≃+* K) ≃ (K →ₐ[ZMod p] K) := {
    toFun := fun σ =>
      { σ.toRingHom with
        commutes' := fun x => by
          change σ (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x
          rw [← ZMod.natCast_zmod_val x]
          simp only [map_natCast] }
    invFun := fun σ =>
      (AlgEquiv.ofBijective σ ⟨σ.injective,
        Finite.surjective_of_injective σ.injective⟩).toRingEquiv
    left_inv := fun σ => RingEquiv.ext fun _ => rfl
    right_inv := fun σ => AlgHom.ext fun _ => rfl }
  rw [Nat.card_congr e]
  exact FiniteField.natCard_algHom_of_finrank_dvd dvd_rfl

private theorem field_size {p : ℕ} [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] : Fintype.card F = p ^ Nat.card (F ≃+* F) := by
  rw [order_aut (p := p) F]
  calc
    Fintype.card F = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) F :=
      Module.card_eq_pow_finrank
    _ = _ := by rw [ZMod.card]

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  refine ⟨field_size (p := p) K, ?_⟩
  constructor
  · rintro ⟨e⟩
    exact ⟨(FiniteField.algEquivOfCardEq p
      ((field_size (p := p) K).trans ((congrArg (p ^ ·) (Nat.card_congr e.toEquiv)).trans (field_size (p := p) L).symm))).toRingEquiv⟩
  · rintro ⟨e⟩
    refine ⟨{
      toFun := fun σ => e.symm.trans (σ.trans e)
      invFun := fun τ => e.trans (τ.trans e.symm)
      left_inv := fun _ => RingEquiv.ext fun x => by simp
      right_inv := fun _ => RingEquiv.ext fun x => by simp
      map_mul' := fun _ _ => RingEquiv.ext fun x => by simp }⟩
