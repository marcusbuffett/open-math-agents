import OMAStatements.S_mo_437251
import Mathlib

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

theorem OMA.solution : type_of% @OMA.S_mo_437251.main := by
  classical
  intro E _ _ T κ hκ ⟨x, hx, hxκ⟩
  let K := fun t => κ (T - t)
  have hK : ContDiff ℝ ∞ K := hκ.comp (by fun_prop)
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image (f := fun t => ‖K t‖)
    hK.continuous.norm.continuousOn
  let M := max b 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right b 1)
  have hbound t (ht : t ∈ Icc 0 T) : ‖K t‖ ≤ M :=
    (hb (mem_image_of_mem _ ht)).trans (le_max_left b 1)
  have hT : 0 < T := hx.1.trans hx.2
  let W := fun t => M⁻¹ * ‖K t‖ ^ 2
  have hW : Continuous W := continuous_const.mul (hK.continuous.norm.pow 2)
  have hW₀ t : 0 ≤ W t := mul_nonneg (inv_nonneg.2 hM.le) (sq_nonneg _)
  have hWi : IntervalIntegrable W volume 0 T := hW.intervalIntegrable 0 T
  have hJ : 0 < ∫ t in (0 : ℝ)..T, W t := by
    apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hW₀) hWi).mpr
    refine ⟨hT, ?_⟩
    have hs : (Function.support W ∩ Ioo 0 T).Nonempty := by
      refine ⟨x, ?_, hx⟩
      exact mul_ne_zero (inv_ne_zero hM.ne') (pow_ne_zero _ (norm_ne_zero_iff.mpr hxκ))
    exact ((hW.isOpen_support.inter isOpen_Ioo).measure_pos volume hs).trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  refine ⟨(∫ t in (0 : ℝ)..T, W t) / 2, by linarith, ?_⟩
  intro s
  let g := fun (n : ℕ) (t : ℝ) => ∏ u ∈ s, (1 - Real.exp (-(n : ℝ) * (t - u) ^ 2))
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    apply contDiff_prod
    intro u _
    fun_prop
  have hgI n t : g n t ∈ Icc 0 1 := by
    have hlo u : 0 ≤ 1 - Real.exp (-(n : ℝ) * (t - u) ^ 2) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg n)) (sq_nonneg _)))
    exact ⟨Finset.prod_nonneg fun u _ => hlo u,
      Finset.prod_le_one (fun u _ => hlo u) (fun _ _ => sub_le_self _ (Real.exp_pos _).le)⟩
  have hconv (t : ℝ) (ht : t ∉ s) : Tendsto (fun n => g n t) atTop (𝓝 1) := by
    have hh (u : ℝ) (hu : u ∈ s) : Tendsto
        (fun n : ℕ => 1 - Real.exp (-(n : ℝ) * (t - u) ^ 2)) atTop (𝓝 1) := by
      have htu : t - u ≠ 0 := sub_ne_zero.mpr (fun h => ht (h ▸ hu))
      have hneg : Tendsto (fun n : ℕ => -(n : ℝ) * (t - u) ^ 2) atTop atBot := by
        simp only [neg_mul]
        exact tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero htu))
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
    simpa only [g, Finset.prod_const_one] using tendsto_finsetProd (a := fun _ : ℝ => (1 : ℝ)) s hh
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∉ s := by
    exact ae_iff.mpr (by simpa using s.finite_toSet.measure_zero (volume.restrict (Ioc 0 T)))
  have hlim : Tendsto (fun n => ∫ t in (0 : ℝ)..T, g n t * W t) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, W t)) := by
    simp only [intervalIntegral.integral_of_le hT.le]
    apply tendsto_integral_of_dominated_convergence W
    · intro n
      exact ((hg n).continuous.mul hW).aestronglyMeasurable
    · exact hWi.1
    · intro n
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgI n t).1 (hW₀ t))]
        exact mul_le_of_le_one_left (hW₀ t) (hgI n t).2
    · filter_upwards [hae] with t ht
      simpa using (hconv t ht).mul_const (W t)
  obtain ⟨n, hn⟩ := (tendsto_const_nhds.eventually_lt hlim (show
      (∫ t in (0 : ℝ)..T, W t) / 2 < ∫ t in (0 : ℝ)..T, W t by linarith)).exists
  let f := fun t => (g n t * M⁻¹) • K t
  refine ⟨f, ((hg n).mul contDiff_const).smul hK, ?_, ?_, ?_⟩
  · intro t ht
    have hs₀ : 0 ≤ g n t * M⁻¹ := mul_nonneg (hgI n t).1 (inv_nonneg.2 hM.le)
    change ‖(g n t * M⁻¹) • K t‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀, mul_assoc]
    calc
      g n t * (M⁻¹ * ‖K t‖) ≤ 1 * (M⁻¹ * M) :=
        mul_le_mul (hgI n t).2 (mul_le_mul_of_nonneg_left (hbound t ht) (inv_nonneg.2 hM.le))
          (mul_nonneg (inv_nonneg.2 hM.le) (norm_nonneg _)) zero_le_one
      _ = 1 := by simp [hM.ne']
  · intro t ht
    have hz : g n t = 0 := Finset.prod_eq_zero ht (by simp)
    simp [f, hz]
  · have heq : (∫ t in (0 : ℝ)..T, ⟪f t, κ (T - t)⟫_ℝ) =
        ∫ t in (0 : ℝ)..T, g n t * W t := by
      apply intervalIntegral.integral_congr
      intro t _
      simp [f, K, W, real_inner_smul_left, mul_assoc]
    rwa [heq]
