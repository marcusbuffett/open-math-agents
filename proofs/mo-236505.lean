import OMAStatements.S_mo_236505
import Mathlib

open OMA.S_mo_236505
open scoped BigOperators

private def perm (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | _ => 2

private noncomputable def firstLaw : JointHistogram where
  density i j := if j.val = perm i then 1 / 4 else 0
  nonnegative := by
    intro i j
    split <;> norm_num
  x_uniform := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four, perm]
  y_uniform := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four, perm]

private noncomputable def secondLaw : JointHistogram where
  density i j := if i.val / 2 = j.val / 2 then 1 / 8 else 0
  nonnegative := by
    intro i j
    split <;> norm_num
  x_uniform := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four]
  y_uniform := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four]

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  have hFirst : correlation firstLaw = 0 := by
    norm_num [correlation, firstLaw, Fin.sum_univ_four, perm]
  have hSecond : correlation secondLaw = 3 / 4 := by
    norm_num [correlation, secondLaw, Fin.sum_univ_four]
  have iFirst : mutualInformation firstLaw = Real.log 4 := by
    norm_num [mutualInformation, firstLaw, Fin.sum_univ_four, perm]; ring
  have iSecond : mutualInformation secondLaw = Real.log 2 := by
    norm_num [mutualInformation, secondLaw, Fin.sum_univ_four]; ring
  refine ⟨firstLaw, secondLaw, ?_⟩
  rw [hFirst, hSecond, iFirst, iSecond]
  exact ⟨le_rfl, by norm_num, Real.log_lt_log (by norm_num) (by norm_num)⟩
