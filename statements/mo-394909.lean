import Mathlib

/-!
# Global sections of canonical line bundle on projective curve with everywhere vanishing derivative

Source: https://mathoverflow.net/questions/394909
Credit: @marcusbuffett
-/

namespace OMA.S_mo_394909

open scoped BigOperators

/-- The divisor description of the global sections: the order at each point is
at least the negative of the divisor coefficient. Orders at points are
trivial on nonzero constants. -/
def sections {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (v : ι → AddValuation L (WithTop ℤ))
    (hv : ∀ (i : ι) (a : k), a ≠ 0 → v i (algebraMap k L a) = 0)
    (c : ι → ℤ) : Submodule k L where
  carrier := {x | ∀ i, ((-c i : ℤ) : WithTop ℤ) ≤ v i x}
  zero_mem' := by simp [AddValuation.map_zero]
  add_mem' hx hy i := (le_min (hx i) (hy i)).trans ((v i).map_add _ _)
  smul_mem' a x hx i := by
    by_cases ha : a = 0
    · simp [ha, AddValuation.map_zero]
    simpa [Algebra.smul_def, AddValuation.map_mul, hv i a ha] using hx i

instance powerScalarSurjective (k : Type*) [Field k] (p : ℕ)
    [ExpChar k p] [PerfectRing k p] :
    RingHomSurjective (frobeniusEquiv k p).toRingHom :=
  ⟨(frobeniusEquiv k p).surjective⟩

noncomputable def powerMap (k L : Type*) [Field k] [Field L] [Algebra k L]
    (p : ℕ) [ExpChar k p] [ExpChar L p] [PerfectRing k p] :
    L →ₛₗ[(frobeniusEquiv k p).toRingHom] L where
  toFun := frobenius L p
  map_add' := (frobenius L p).map_add
  map_smul' := by
    intro a x
    change (a • x) ^ p = (a ^ p) • x ^ p
    simp [Algebra.smul_def, mul_pow]

/-- The desired dimension is the dimension of the section space of
the coefficientwise floor of the canonical divisor divided by the characteristic.
The formula applies to all divisors described by their orders, hence to the
effective canonical divisor in the question. -/
theorem main : ∀
    (k L ι : Type*) [Field k] [Field L] [Algebra k L] (p : ℕ)
    [ExpChar k p] [ExpChar L p] [PerfectRing k p] (_ : 0 < p)
    (v : ι → AddValuation L (WithTop ℤ))
    (hv : ∀ (i : ι) (a : k), a ≠ 0 → v i (algebraMap k L a) = 0)
    (c : ι → ℤ),
    Module.finrank k (↥(sections v hv c ⊓ (powerMap k L p).range)) =
      Module.finrank k (↥(sections v hv (fun i => c i / (p : ℤ)))) := by
  sorry

end OMA.S_mo_394909
