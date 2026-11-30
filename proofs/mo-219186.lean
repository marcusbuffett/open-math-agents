import OMAStatements.S_mo_219186
import Mathlib

open MeasureTheory Filter Set OMA.S_mo_219186
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_219186.main := by
  have hpart (n : ℕ) (k : Fin (n + 1)) : unitMeasure (part n k) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    calc
      unitMeasure (part n k) ≤ volume (part n k) := Measure.restrict_le_self _
      _ = _ := by
        rw [part, Real.volume_Ico, ← sub_div]
        congr 2
        ring
  have hconst (n : ℕ) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : averages n x = 1 := by
    let d : ℝ := (n : ℝ) + 1
    have hd : 0 < d := by dsimp [d]; positivity
    have hx0 : 0 ≤ x * d := mul_nonneg hx.1 hd.le
    have hy : x * d < d := by simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hd
    have hk : ⌊x * d⌋₊ < n + 1 := by
      have h : (⌊x * d⌋₊ : ℝ) < (n : ℝ) + 1 := (Nat.floor_le hx0).trans_lt hy
      exact_mod_cast h
    let k : Fin (n + 1) := ⟨⌊x * d⌋₊, hk⟩
    have hmem : ∀ j : Fin (n + 1), x ∈ part n j ↔ j = k := by
      intro j
      have h : x ∈ part n j ↔ (j.val : ℝ) ≤ x * d ∧ x * d < j.val + 1 := by
        exact and_congr (div_le_iff₀ hd) (lt_div_iff₀ hd)
      rw [h, ← Nat.floor_eq_iff hx0]
      exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ congrArg Fin.val h.symm⟩
    unfold averages
    rw [Finset.sum_eq_single k]
    · rw [u, indicator_of_mem ((hmem k).2 rfl)]
      exact one_div_mul_cancel (ne_of_gt hd)
    · intro j _ hj
      rw [u, indicator_of_notMem (mt (hmem j).1 hj), mul_zero]
    · simp
  refine ⟨fun i ↦ measurable_const.indicator measurableSet_Ico, ?_, hconst, ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hbound : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hbound.comp (tendsto_comap : Tendsto Sigma.fst (comap Sigma.fst atTop) atTop))
      (fun _ ↦ zero_le) ?_
    intro i
    apply (measure_mono (show {x | ε ≤ dist (u i x) 0} ⊆ part i.1 i.2 from ?_)).trans
      (hpart i.1 i.2)
    intro x h
    by_contra hx
    simp [u, indicator_of_notMem hx, not_le.mpr hε] at h
  · intro J l _ j h
    have h₀ := tendstoInMeasure_iff_dist.mp h (1 / 2) (by norm_num)
    have h₁ : (fun i ↦ unitMeasure {x | (1 / 2 : ℝ) ≤ dist (averages (j i) x) 0}) =
        fun _ ↦ (1 : ENNReal) := by
      funext i
      have hmeas : Measurable (averages (j i)) := by
        unfold averages
        exact Finset.measurable_fun_sum _ (fun k _ ↦ measurable_const.mul
          (measurable_const.indicator measurableSet_Ico))
      rw [unitMeasure, Measure.restrict_apply (measurableSet_le measurable_const (hmeas.dist measurable_const))]
      have he : {x | (1 / 2 : ℝ) ≤ dist (averages (j i) x) 0} ∩ Ico 0 1 = Ico 0 1 := by
        refine inter_eq_right.mpr (fun x hx ↦ ?_)
        simp [hconst _ _ hx]
        norm_num
      rw [he, Real.volume_Ico]
      norm_num
    rw [h₁] at h₀
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₀)
