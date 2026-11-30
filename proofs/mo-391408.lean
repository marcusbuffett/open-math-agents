import OMAStatements.S_mo_391408
import Mathlib

open Finset OMA.S_mo_391408
open scoped BigOperators ArithmeticFunction.Moebius

theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a _
  dsimp only
  set S := progression N q a
  have hdiag : ∑ n ∈ S, μ n * μ n = ((S.filter Squarefree).card : ℤ) := by
    simp_rw [← sq, ArithmeticFunction.moebius_sq]
    rw [← sum_filter]
    simp
  have htotal : offDiagonal S + ((S.filter Squarefree).card : ℤ) = (∑ n ∈ S, μ n) ^ 2 := by
    rw [← hdiag, offDiagonal, ← sum_add_distrib, pow_two, sum_mul_sum]
    apply sum_congr rfl
    intro n hn
    exact sum_erase_add _ _ hn
  have hle : ((S.filter Squarefree).card : ℤ) ≤ S.card := by
    exact_mod_cast card_filter_le S Squarefree
  have hnon : (0 : ℤ) ≤ (S.filter Squarefree).card := by positivity
  omega
