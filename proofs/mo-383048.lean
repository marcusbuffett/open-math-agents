import OMAStatements.S_mo_383048
import Mathlib

open OMA.S_mo_383048

private theorem squareNegOneFive [Fact (Nat.Prime 5)] :
    ∃ z : ℤ_[5], z ^ 2 = -1 := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hP : P.aeval (2 : ℤ_[5]) = 5 := by norm_num [P]
  have hP' : P.derivative.aeval (2 : ℤ_[5]) = 4 := by
    have htwo : Polynomial.aeval (2 : ℤ_[5]) (2 : Polynomial ℤ) = 2 :=
      Polynomial.aeval_natCast 2 2
    norm_num [P, Polynomial.derivative_pow, htwo]
  have h₅ : ‖(5 : ℤ_[5])‖ < 1 := by
    exact PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl 5)
  have h₄ : ‖(4 : ℤ_[5])‖ = 1 := by
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := P) (a := (2 : ℤ_[5])) (by simpa [hP, hP', h₄] using h₅)
  exact ⟨z, eq_neg_of_add_eq_zero_left (by simpa [P] using hz)⟩

private theorem residueNoSquare : ∀ y : ZMod 3, y ^ 2 ≠ -1 := by decide

private theorem noSquareNegOneThree [Fact (Nat.Prime 3)] :
    ¬ ∃ z : ℚ_[3], z ^ 2 = -1 := by
  rintro ⟨z, hz⟩
  have hn : ‖z‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg (fun x : ℚ_[3] => ‖x‖) hz
  let x : ℤ_[3] := ⟨z, by nlinarith [norm_nonneg z]⟩
  have hx : x ^ 2 = -1 := by
    apply Subtype.coe_injective
    push_cast
    exact hz
  have hred : (PadicInt.toZMod x) ^ 2 = -1 := by
    simpa using congrArg PadicInt.toZMod hx
  exact residueNoSquare _ hred

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, hS, _, h⟩
  let := hS
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e₃⟩ := h 3
  obtain ⟨e₅⟩ := h 5
  let g : S →+* ℚ_[3] :=
    ((algebraMap ℤ_[3] ℚ_[3]).comp e₃.toRingHom).comp (algebraMap S _)
  have hg (s : (denominators 5).map (Int.castRingHom S)) : IsUnit (g s) := by
    obtain ⟨n, hn, he⟩ := s.property
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact (show ¬ IsUnit (0 : ZMod 5) from not_isUnit_zero) hn
    rw [← he]
    change IsUnit (g (n : S))
    rw [map_intCast]
    exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hn0)
  let f : Localization ((denominators 5).map (Int.castRingHom S)) →+* ℚ_[3] :=
    IsLocalization.lift hg
  obtain ⟨x, hx⟩ := squareNegOneFive
  let j := f.comp e₅.symm.toRingHom
  apply noSquareNegOneThree
  exact ⟨j x, by simpa using congrArg j hx⟩
