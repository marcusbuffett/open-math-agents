import OMAStatements.S_mo_132842
import Mathlib

open OMA.S_mo_132842

open Matrix

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  classical
  intro n hn
  have h₁ (V : U n) : IsEigenbasis 1 V := by
    unfold IsEigenbasis
    rw [Submonoid.coe_one, mul_one, Unitary.coe_star_mul_self]
    exact isDiag_one
  have hneg (V : U n) : IsEigenbasis (-1) V := by
    unfold IsEigenbasis
    rw [Unitary.coe_neg, Submonoid.coe_one, mul_neg, mul_one, neg_mul,
      Unitary.coe_star_mul_self]
    exact isDiag_one.neg
  have hne : (-1 : U n) ≠ 1 := by
    intro h
    let i : Fin n := ⟨0, hn⟩
    have hh := congrArg (fun V : U n => (V : Matrix (Fin n) (Fin n) ℂ) i i) h
    have hh' : (-1 : ℂ) = 1 := by simpa [Unitary.coe_neg] using hh
    norm_num at hh'
  refine ⟨h₁, ?_⟩
  intro chooseBasis hchoose
  let fixed (A : U n) := if A = 1 then 1 else chooseBasis A
  let twoCycle (A : U n) := if A = 1 then -1 else if A = -1 then 1 else chooseBasis A
  refine ⟨fixed, twoCycle, ?_, ?_, by simp [fixed], by simp [twoCycle, hne],
    by simp [twoCycle, hne], ?_⟩
  · intro A
    by_cases h : A = 1
    · simpa [fixed, h] using h₁ 1
    · simpa [fixed, h] using hchoose A
  · intro A
    by_cases h : A = 1
    · simpa [twoCycle, h] using h₁ (-1)
    · by_cases h' : A = -1
      · simpa [twoCycle, h, h', hne] using hneg 1
      · simpa [twoCycle, h, h'] using hchoose A
  · have hfixed : fixed 1 = 1 := by simp [fixed]
    have hcycle : twoCycle 1 = -1 := by simp [twoCycle]
    rw [hfixed, hcycle]
    change (1 : Matrix (Fin n) (Fin n) ℂ).charpoly ≠
      (-1 : Matrix (Fin n) (Fin n) ℂ).charpoly
    intro he
    have hd : (-1 : Matrix (Fin n) (Fin n) ℂ) = diagonal fun _ => -1 := by
      rw [← diagonal_one, ← diagonal_neg]
    rw [hd, charpoly_one, charpoly_diagonal] at he
    have hh := congrArg (Polynomial.eval (1 : ℂ)) he
    have hh' : (0 : ℂ) = (1 + 1) ^ n := by simpa [Nat.ne_of_gt hn] using hh
    exact (pow_ne_zero n (by norm_num : (1 : ℂ) + 1 ≠ 0)) hh'.symm
