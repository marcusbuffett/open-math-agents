import OMAStatements.S_mo_164333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf hcube
  let a := f 1
  have heq : (f : ℤ_[2] → ℤ_[2]) = fun x => a * x := by
    apply PadicInt.denseRange_natCast.equalizer hf (continuous_const.mul continuous_id)
    funext n
    change f (n : ℤ_[2]) = a * n
    simpa [a, nsmul_eq_mul, mul_comm] using map_nsmul f n (1 : ℤ_[2])
  have ha : a ^ 3 = 1 := by
    have h := hcube (1 : ℤ_[2])
    change (f : ℤ_[2] → ℤ_[2]) (f (f 1)) = 1 at h
    rw [heq] at h
    simpa [pow_succ, mul_assoc] using h
  have hfactor : (a - 1) * (a ^ 2 + a + 1) = 0 := by
    calc
      _ = a ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr ha
  have ha1 : a = 1 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · have hmod := congrArg (PadicInt.toZMod (p := 2)) h
      simp only [map_add, map_pow, map_one, map_zero] at hmod
      generalize PadicInt.toZMod a = b at hmod
      fin_cases b <;> exact False.elim (by revert hmod; decide)
  intro x
  simp [heq, ha1]
