import OMAStatements.S_mo_252381
import Mathlib

open MeasureTheory Filter OMA.S_mo_252381
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_252381.main := by
  intro T hT
  let s : Set ℝ := Set.range fun p : ℕ × ℕ ↦ grid T p.1 p.2
  let φ : ℝ → ℝ := s.indicator fun _ ↦ 1
  have hs : s.Countable := Set.countable_range _
  have ha : φ =ᵐ[volume] 0 :=
    (hs.ae_notMem volume).mono fun _ hx ↦ Set.indicator_of_notMem hx _
  have hφ (n i : ℕ) : φ (grid T n i) = 1 :=
    Set.indicator_of_mem (Set.mem_range_self (n, i)) _
  have hzero (n : ℕ) : grid T n 0 = 0 := by simp [grid]
  have hend (n : ℕ) : grid T n (n + 1) = T := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmesh : Tendsto (fun n : ℕ ↦ T / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 h)
  refine ⟨φ, measurable_const.indicator hs.measurableSet, ha, hmesh, ?_, ?_⟩
  · intro n
    calc
      _ = ∑ i ∈ Finset.range (n + 1), (grid T n (i + 1) - grid T n i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hφ]
        rw [show (∫ t in grid T n i..grid T n (i + 1), (1 - φ t) ^ 2) =
            ∫ _ in grid T n i..grid T n (i + 1), (1 : ℝ) by
          apply intervalIntegral.integral_congr_ae
          exact ha.mono fun t ht _ ↦ by simp [ht]]
        simp
      _ = T := by rw [Finset.sum_range_sub, hzero, hend, sub_zero]
  · intro Ω B n ω
    simp_rw [hφ, one_mul]
    rw [Finset.sum_range_sub (fun i ↦ B (grid T n i) ω), hzero, hend]
