import OMAStatements.S_mo_356761
import Mathlib

open MeasureTheory Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  intro X Y _ _ _ _ _ _ μ _ g _ _ L hL
  let d : ℕ → X := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  let f (x : X) (y : Y) : ℝ := ((g x).rnDeriv μ y).toReal
  let F (p : X × Y) (n : ℕ) : ℝ := f (d n) p.2 + (L : ℝ) * dist p.1 (d n)
  have hF (p : X × Y) : BddBelow (range (F p)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)⟩
  let h (p : X × Y) : ℝ := ⨅ n, F p n
  refine ⟨h, Measurable.iInf (fun n ↦ ?_), ?_, ?_⟩
  · exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_snd).add
      (measurable_const.mul (((continuous_id.dist continuous_const).measurable).comp measurable_fst))
  · intro y
    have bound (x x' : X) : h (x, y) - h (x', y) ≤ (L : ℝ) * dist x x' := by
      apply sub_le_iff_le_add.mpr
      rw [add_comm, ← sub_le_iff_le_add]
      apply le_ciInf
      intro n
      have hi := ciInf_le (hF (x, y)) n
      have ht := mul_le_mul_of_nonneg_left (dist_triangle x x' (d n)) L.coe_nonneg
      dsimp [h, F] at hi ⊢
      linarith
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by have hh := bound x' x; rw [dist_comm x' x] at hh; linarith, bound x x'⟩
  · intro x
    filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ hL x (d n))] with y hy
    apply le_antisymm
    · by_contra! hbad
      let ε : ℝ := (h (x, y) - f x y) / (2 * (L : ℝ) + 1)
      have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
      obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 (hd x) ε hε
      obtain ⟨n, rfl⟩ := hz
      have ha := (abs_le.mp (by simpa [f, Real.dist_eq] using hy n)).1
      change -(↑L * dist x (d n)) ≤ f x y - f (d n) y at ha
      have hb := ciInf_le (hF (x, y)) n
      have hc := mul_le_mul_of_nonneg_left hzx.le (show 0 ≤ 2 * (L : ℝ) by positivity)
      have he := (div_mul_cancel₀ (h (x, y) - f x y)
        (show 2 * (L : ℝ) + 1 ≠ 0 by positivity))
      change ε * (2 * (L : ℝ) + 1) = _ at he
      change h (x, y) ≤ f (d n) y + (L : ℝ) * dist x (d n) at hb
      nlinarith
    · apply le_ciInf
      intro n
      have ha := (abs_le.mp (by simpa [f, Real.dist_eq] using hy n)).2
      change f x y - f (d n) y ≤ ↑L * dist x (d n) at ha
      change f x y ≤ f (d n) y + (L : ℝ) * dist x (d n)
      linarith
