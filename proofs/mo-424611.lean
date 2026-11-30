import OMAStatements.S_mo_424611

open OMA.S_mo_424611
open scoped BigOperators

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424611.main := by
  intro Ω _ μ rate hrate initial arrivals law τ hτ hc
  obtain ⟨s, t, hst⟩ := hτ
  have heq : {ω | arrivals ω (τ s) = 0} =ᵐ[μ] {ω | arrivals ω (τ t) = 0} := by
    filter_upwards [hc] with ω hw
    have h : arrivals ω (τ s) = arrivals ω (τ t) := Nat.add_left_cancel (hw s t)
    change (arrivals ω (τ s) = 0) = (arrivals ω (τ t) = 0)
    rw [h]
  have hm := measure_congr heq
  rw [law (τ s) 0, law (τ t) 0] at hm
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at hm
  have hre := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hre
  have ht := Real.exp_injective hre
  exact hst (NNReal.eq (mul_left_cancel₀ hrate.ne' (neg_injective ht)))
