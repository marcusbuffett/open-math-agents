import OMAStatements.S_mo_287905
import Mathlib

open OMA.S_mo_287905 Set MeasureTheory MeasureTheory.Measure Filter Topology InnerProductSpace

private theorem dpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < boundaryDistance x :=
  lt_min hx.1 (sub_pos.mpr hx.2)

private theorem dcont : Continuous boundaryDistance :=
  continuous_id.min (continuous_const.sub continuous_id)

private theorem integrableDist {r : ℝ} (hr : r < 1) :
    IntegrableOn (fun x : ℝ => boundaryDistance x ^ (-r)) (Ioo 0 1) := by
  have h₁ : IntervalIntegrable (fun x : ℝ => x ^ (-r)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h₂ : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-r)) volume 0 1 := by
    simpa using (h₁.comp_sub_left 1).symm
  have h₁' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h₁
  have h₂' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h₂
  apply (h₁'.add h₂').mono' (dcont.measurable.pow_const _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
    with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (dpos x hx).le _)]
  change (min x (1 - x)) ^ (-r) ≤ x ^ (-r) + (1 - x) ^ (-r)
  rcases le_total x (1 - x) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _)

private theorem boundaryPair {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1 / 2) :
    innerBoundary ε = {ε, 1 - ε} := by
  ext x
  change (x ∈ Ioo (0 : ℝ) 1 ∧ min x (1 - x) = ε) ↔ x ∈ ({ε, 1 - ε} : Set ℝ)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, he⟩
    rcases le_total x (1 - x) with h | h
    · exact Or.inl ((min_eq_left h).symm.trans he)
    · rw [min_eq_right h] at he
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · refine ⟨⟨h₀, by linarith⟩, min_eq_left (by linarith)⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [min_eq_right (by linarith)]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_287905.main := by
  intro M
  let C := |M| + 1
  refine ⟨fun _ => C, 2 * C ^ 2, harmonicOnNhd_const C, ?_, ?_, ?_⟩
  · have hC : 1 ≤ C := by unfold C; linarith [abs_nonneg M]
    nlinarith [le_abs_self M, sq_nonneg (C - 1)]
  · have hconst : Tendsto (fun _ : ℝ => 2 * C ^ 2) (𝓝[>] 0) (𝓝 (2 * C ^ 2)) :=
      tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with ε h₀ h₁
    change 0 < ε at h₀
    change ε < 1 / 2 at h₁
    rw [boundaryPair h₀ h₁, integral_const, measureReal_restrict_apply_univ]
    have hm : hausdorffMeasure 0 ({ε, 1 - ε} : Set ℝ) = 2 := by
      have hdis : Disjoint ({ε} : Set ℝ) {1 - ε} := disjoint_singleton.mpr (by linarith)
      rw [← singleton_union, measure_union hdis (measurableSet_singleton _),
        hausdorffMeasure_zero_singleton, hausdorffMeasure_zero_singleton]
      norm_num
    rw [measureReal_def, hm]
    simp [sq_abs, smul_eq_mul]
  · intro r hr0 hr1
    let scale (n : ℕ) : ℝ := n + 1
    let ρ (n : ℕ) (x : ℝ) :=
      if boundaryDistance x < (scale n)⁻¹ then boundaryDistance x else scale n
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    have hρ (n : ℕ) : Measurable (ρ n) :=
      Measurable.ite (measurableSet_lt dcont.measurable measurable_const)
        dcont.measurable measurable_const
    have hs (n : ℕ) : 1 ≤ scale n := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hscale : Tendsto scale atTop atTop :=
      by simpa [scale, Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hε : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hscale
    have hdom : Integrable (fun x => 1 + boundaryDistance x ^ (-r)) μ :=
      (integrableOn_const (by simp [Real.volume_Ioo])).add (integrableDist hr1)
    have ha : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have hlim : Tendsto (fun n => ∫ x, ρ n x ^ (-r) ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence
          (F := fun n x => ρ n x ^ (-r)) (f := fun _ => 0)
          (fun x => 1 + boundaryDistance x ^ (-r))
          (Eventually.of_forall fun n => ((hρ n).pow_const _).aestronglyMeasurable)
          (Eventually.of_forall fun n => by
            filter_upwards [ha] with x hx
            unfold ρ
            split
            · rw [Real.norm_of_nonneg (Real.rpow_nonneg (dpos x hx).le _)]
              linarith
            · rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hs n)) _)]
              exact (Real.rpow_le_one_of_one_le_of_nonpos (hs n) (by linarith)).trans
                (le_add_of_nonneg_right (Real.rpow_nonneg (dpos x hx).le _)))
          hdom
          (by
            filter_upwards [ha] with x hx
            apply ((tendsto_rpow_neg_atTop hr0).comp hscale).congr'
            filter_upwards [hε.eventually (Iio_mem_nhds (dpos x hx))] with n hn
            exact congrArg (fun y : ℝ => y ^ (-r)) (if_neg (not_lt_of_ge hn.le)).symm)
    have hscaled : Tendsto (fun n => (1 - r) * (C ^ 2 * ∫ x, ρ n x ^ (-r) ∂μ))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlim.const_mul (C ^ 2)).const_mul (1 - r)
    obtain ⟨n, hn⟩ := (hscaled.eventually (Iio_mem_nhds zero_lt_one)).exists
    refine ⟨ρ n, (scale n)⁻¹, hρ n, inv_pos.mpr (zero_lt_one.trans_le (hs n)), ?_, ?_, ?_⟩
    · intro x hx
      unfold ρ
      split
      · exact dpos x hx
      · exact zero_lt_one.trans_le (hs n)
    · intro x hx hεx
      simp only [ρ, if_pos hεx, le_refl, true_and]
      linarith [dpos x hx]
    · simpa only [sq_abs, integral_const_mul] using hn
