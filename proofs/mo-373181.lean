import OMAStatements.S_mo_373181
import Mathlib

open scoped BigOperators Cyclotomic

private theorem powRoot_eq_of_residue {R S : Type*} [CommRing R] [IsDomain R]
    [Field S] {n : ℕ} (hn : 0 < n) (ρ : R →+* S) (hunit : IsUnit (n : S))
    {a b : R} (ha : a ^ n = 1) (hb : b ^ n = 1) (hab : ρ a = ρ b) : a = b := by
  let w := a * b ^ (n - 1)
  have hn' : n - 1 + 1 = n := by omega
  have hwb : w * b = a := by
    rw [show w = a * b ^ (n - 1) by rfl, mul_assoc, ← pow_succ, hn', hb, mul_one]
  have hw₀ : w ^ n = 1 := by
    rw [show w = a * b ^ (n - 1) by rfl, mul_pow, ha, ← pow_mul, Nat.mul_comm,
      pow_mul, hb, one_pow, one_mul]
  have hwρ : ρ w = 1 := by
    rw [show w = a * b ^ (n - 1) by rfl, map_mul, map_pow, hab, mul_comm, ← pow_succ,
      hn', ← map_pow, hb, map_one]
  have hw : w = 1 := by
    by_contra h
    have hs : (∑ i ∈ Finset.range n, w ^ i) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h)
      rw [geom_sum_mul, hw₀, sub_self]
    have hS := congrArg ρ hs
    simp [map_sum, hwρ] at hS
    exact hunit.ne_zero hS
  simpa only [hw, one_mul] using hwb.symm

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ hζ hζL
    hnS hnU hp hq hι hredP hredQ hcong
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp' : zp ^ n = 1 := hι (by rw [map_pow, hp, ← map_pow, hζL.pow_eq_one, map_one, map_one])
  have hq' : zq ^ n = 1 := hι (by rw [map_pow, hq, ← map_pow, hζL.pow_eq_one, map_one, map_one])
  have hzp : zp = ζ ^ p := powRoot_eq_of_residue hn redP hnS hp'
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (by simpa using hredP)
  have hzq : zq = ζ ^ q := powRoot_eq_of_residue hn redQ hnU hq'
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (by simpa using hredQ)
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hζL.powerBasis ℚ).algHom_ext
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, IsPrimitiveRoot.powerBasis_gen,
    ← hp, ← hq, hzp, hzq, map_pow, map_pow]
  calc
    ι ζ ^ p = ι ζ ^ (p % n) := by rw [hζL.eq_orderOf, pow_mod_orderOf]
    _ = ι ζ ^ (q % n) := congrArg (fun k => ι ζ ^ k) hcong
    _ = ι ζ ^ q := by rw [hζL.eq_orderOf, pow_mod_orderOf]
