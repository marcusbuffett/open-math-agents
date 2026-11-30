import OMAStatements.S_mo_394909

open OMA.S_mo_394909
open scoped BigOperators

private theorem order_power_iff {L : Type*} [Field L]
    (v : AddValuation L (WithTop ℤ)) (p : ℕ) (hp : 0 < p) (c : ℤ) (x : L) :
    ((-c : ℤ) : WithTop ℤ) ≤ v (x ^ p) ↔
      ((-(c / (p : ℤ)) : ℤ) : WithTop ℤ) ≤ v x := by
  rw [v.map_pow]
  cases h : v x with
  | top =>
    cases p with
    | zero => omega
    | succ p => simp [succ_nsmul]
  | coe a =>
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe]
    rw [nsmul_eq_mul]
    have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
    have he := Int.le_ediv_iff_mul_le (a := -a) (b := c) hp'
    rw [neg_mul, mul_comm a] at he
    omega

theorem OMA.solution : type_of% @OMA.S_mo_394909.main := by
  intro k L ι _ _ _ p _ _ _ hp v hv c
  let U := sections v hv (fun i => c i / (p : ℤ))
  let W := sections v hv c ⊓ (powerMap k L p).range
  let f := (powerMap k L p).comp U.subtype
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (frobenius_inj L p h)
  have hr : f.range = W := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ⟨y.val, rfl⟩⟩
      intro i
      exact (order_power_iff (v i) p hp (c i) y.val).mpr (y.property i)
    · intro hx
      obtain ⟨y, rfl⟩ := hx.2
      refine ⟨⟨y, fun i => ?_⟩, rfl⟩
      exact (order_power_iff (v i) p hp (c i) y).mp (hx.1 i)
  let σ := frobeniusEquiv k p
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
    RingHomInvPair.of_ringEquiv σ.symm
  let e := LinearEquiv.ofInjective (σ₂₁ := σ.symm.toRingHom) f hf
  have hdim := rank_eq_of_equiv_equiv (frobeniusEquiv k p) e.toAddEquiv
    (frobeniusEquiv k p).bijective (fun a x => e.map_smulₛₗ a x)
  change Module.finrank k W = Module.finrank k U
  rw [← hr]
  exact (congrArg Cardinal.toNat hdim).symm
