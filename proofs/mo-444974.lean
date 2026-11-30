import OMAStatements.S_mo_444974

open OMA.S_mo_444974
open scoped BigOperators

open HahnSeries

theorem OMA.solution : type_of% @OMA.S_mo_444974.main := by
  let K := Lex (HahnSeries ℤ ℝ)
  let y : K := toLex (HahnSeries.single (-1 : ℤ) (1 : ℝ))
  have htwo_pos : (1 : K) < 2 := one_lt_two
  refine ⟨K, inferInstance, inferInstance, inferInstance, AbsoluteValue.abs, 2, y, ?_, ?_, ?_⟩
  · change max |(1 : K)| |(1 : K)| < |(1 : K) + 1|
    rw [← one_add_one_eq_two] at htwo_pos
    rw [abs_one, max_self, abs_of_pos (zero_lt_one.trans htwo_pos)]
    exact htwo_pos
  · change (1 : K) < |(2 : K)|
    simpa only [abs_of_pos (zero_lt_one.trans htwo_pos)] using htwo_pos
  · intro n
    change |(2 : K)| ^ n < |y|
    rw [← abs_pow]
    apply HahnSeries.abs_lt_abs_of_orderTop_ofLex
    change (HahnSeries.single (-1 : ℤ) (1 : ℝ)).orderTop <
      ((2 : HahnSeries ℤ ℝ) ^ n).orderTop
    have htwo : (2 : HahnSeries ℤ ℝ).orderTop = 0 := by
      change (HahnSeries.single 0 (2 : ℝ)).orderTop = 0
      exact HahnSeries.orderTop_single two_ne_zero
    have hp (m : ℕ) : ((2 : HahnSeries ℤ ℝ) ^ m).orderTop = 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, htwo, zero_add]
    rw [hp, HahnSeries.orderTop_single one_ne_zero]
    exact_mod_cast (show (-1 : ℤ) < 0 by decide)
