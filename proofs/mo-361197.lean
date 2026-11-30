import OMAStatements.S_mo_361197
import Mathlib

open OMA.S_mo_361197
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  have shift (M : L ≃ R) :
      cost (reduced w p q) M = cost w M - (∑ l, p l) - (∑ r, q r) := by
    simp only [cost, reduced, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp M q]
  refine ⟨shift, ?_⟩
  intro hn hzero M hM
  obtain ⟨M₀, hM₀, h₀⟩ := hzero
  have base : cost (reduced w p q) M₀ = 0 := by simp [cost, h₀]
  constructor
  · intro hMmin
    have hbound := hMmin M₀ hM₀
    have hsum : cost (reduced w p q) M ≤ 0 := by
      rw [← base, shift, shift]
      linarith
    intro l
    have hterm : reduced w p q l (M l) ≤ cost (reduced w p q) M := by
      exact Finset.single_le_sum (f := fun v => reduced w p q v (M v))
        (fun v _ => hn v (M v) (hM v)) (Finset.mem_univ l)
    exact le_antisymm (hterm.trans hsum) (hn l (M l) (hM l))
  · intro hz N hN
    have hMval : cost (reduced w p q) M = 0 := by simp [cost, hz]
    have hNval : 0 ≤ cost (reduced w p q) N :=
      Finset.sum_nonneg (fun l _ => hn l (N l) (hN l))
    rw [shift] at hMval hNval
    linarith
