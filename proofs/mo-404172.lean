import OMAStatements.S_mo_404172

open OMA.S_mo_404172
open scoped BigOperators

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk hl hq hb hh hkl
  dsimp only
  set m := k / k.gcd l
  set j := l / k.gcd l
  have hm : 0 < m := Nat.div_pos (Nat.gcd_le_left l hk) (Nat.gcd_pos_of_pos_left l hk)
  have hprim : IsPrimitiveRoot (root m) m := by
    simpa [root, mul_comm, mul_left_comm, mul_assoc] using
      Complex.isPrimitiveRoot_exp m hm.ne'
  have hmin := cyclotomic_eq_minpoly_rat hprim hm
  have heval : aeval (root m) (cyclotomic m ℚ) = 0 := by
    rw [hmin]
    exact minpoly.aeval ℚ (root m)
  have hphase (a : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (h * j * a : ℕ) / (m : ℂ)) =
        root m ^ (h * j * a) := by
    rw [root, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum :
      (∑ a ∈ exponents m q b,
        Complex.exp (2 * Real.pi * Complex.I * (h * j * a : ℕ) / (m : ℂ))) =
        aeval (root m) (phasePolynomial h j m q b) := by
    simp only [phasePolynomial, map_sum, map_pow, aeval_X, hphase]
  have hrem : aeval (root m) (phaseRemainder h j m q b) =
      aeval (root m) (phasePolynomial h j m q b) := by
    unfold phaseRemainder
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, heval, zero_mul, sub_zero]
  have hzero : aeval (root m) (phaseRemainder h j m q b) = 0 ↔
      phaseRemainder h j m q b = 0 := by
    constructor
    · intro hz
      have hd := minpoly.dvd ℚ (root m) hz
      rw [← hmin] at hd
      by_contra hn
      have hle := natDegree_le_of_dvd hd hn
      have hc : cyclotomic m ℚ ≠ 1 := by
        intro he
        simp [he] at heval
      have hlt := natDegree_modByMonic_lt (phasePolynomial h j m q b)
        (cyclotomic.monic m ℚ) hc
      exact (not_lt_of_ge hle hlt)
    · intro hz
      rw [hz, map_zero]
  rw [hsum, ← hrem]
  exact ⟨rfl, not_congr hzero⟩
