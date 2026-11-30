import OMAStatements.S_mo_372127
import Mathlib

open OMA.S_mo_372127

noncomputable local instance : LieRing WordAlgebra := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℚ WordAlgebra := LieAlgebra.ofAssociativeAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_372127.main := by
  classical
  have hl (b : Bool) : expand (letter b) = MonoidAlgebra.single (word [b]) 1 := by
    simp [expand, letter, word, MonoidAlgebra.of]
  have hb : expand ⁅letter true, letter false⁆ =
      MonoidAlgebra.single (word [true, false]) 1 -
        MonoidAlgebra.single (word [false, true]) 1 := by
    rw [LieHom.map_lie, hl, hl, Ring.lie_def]
    simp [MonoidAlgebra.single_mul_single, word]
  have h₁ : expand relation₁ =
      MonoidAlgebra.single (word [true, false]) 1 -
        MonoidAlgebra.single (word [false, true]) 1 -
          MonoidAlgebra.single (word [false]) 1 := by
    rw [relation₁, map_sub, hb, hl]
  have h₂ : expand relation₂ =
      MonoidAlgebra.single (word [true, false]) 1 -
        MonoidAlgebra.single (word [false, true]) 1 -
          MonoidAlgebra.single (word [true]) 1 := by
    rw [relation₂, map_sub, hb, hl]
  have hdiff : relation₁ - relation₂ = letter true - letter false := by
    unfold relation₁ relation₂
    abel
  have coeff_sub (f g : WordAlgebra) (w : FreeMonoid Bool) :
      (f - g).coeff w = f.coeff w - g.coeff w := rfl
  have coeff_single (a b : FreeMonoid Bool) :
      (MonoidAlgebra.single a (1 : ℚ)).coeff b = if a = b then 1 else 0 := by
    change (Finsupp.single a (1 : ℚ)) b = _
    exact Finsupp.single_apply
  have word_inj {a b : List Bool} (h : a ≠ b) : word a ≠ word b :=
    fun he => h (FreeMonoid.ofList.injective he)
  have coeff_zero (xs : List Bool) (w : FreeMonoid Bool) (h : xs.length < w.length) :
      (MonoidAlgebra.single (word xs) (1 : ℚ)).coeff w = 0 := by
    have hne : word xs ≠ w := by
      intro he
      have hh : (word xs).length = w.length := congrArg FreeMonoid.length he
      change xs.length = w.length at hh
      omega
    rw [coeff_single, if_neg hne]
  have hcross := word_inj (a := [false, true]) (b := [true, false]) (by decide)
  have hfalse := word_inj (a := [false]) (b := [true, false]) (by decide)
  have htrue := word_inj (a := [true]) (b := [true, false]) (by decide)
  have hw₁ : (expand relation₁).coeff (word [true, false]) = 1 := by
    simp only [h₁, coeff_sub, coeff_single,
      if_true, if_neg hcross, if_neg hfalse, sub_zero]
  have hw₂ : (expand relation₂).coeff (word [true, false]) = 1 := by
    simp only [h₂, coeff_sub, coeff_single,
      if_true, if_neg hcross, if_neg htrue, sub_zero]
  refine ⟨⟨?_, ⟨word [true, false], rfl, by rw [hw₁]; norm_num⟩⟩,
    ⟨?_, ⟨word [true, false], rfl, by rw [hw₂]; norm_num⟩⟩, hw₁, hw₂, hdiff, ?_⟩
  · intro w h
    rw [h₁, coeff_sub, coeff_sub,
      coeff_zero [true, false] w h, coeff_zero [false, true] w h,
      coeff_zero [false] w (by simpa using Nat.lt_trans (by decide : 1 < 2) h)]
    norm_num
  · intro w h
    rw [h₂, coeff_sub, coeff_sub,
      coeff_zero [true, false] w h, coeff_zero [false, true] w h,
      coeff_zero [true] w (by simpa using Nat.lt_trans (by decide : 1 < 2) h)]
    norm_num
  · rw [hdiff]
    constructor
    · intro w h
      rw [map_sub, hl, hl, coeff_sub,
        coeff_zero [true] w h, coeff_zero [false] w h]
      norm_num
    · refine ⟨word [true], rfl, ?_⟩
      rw [map_sub, hl, hl, coeff_sub]
      have hne := word_inj (a := [false]) (b := [true]) (by decide)
      simp only [coeff_single, if_true, if_neg hne, sub_zero]
      exact one_ne_zero
