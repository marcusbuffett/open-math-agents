import OMAStatements.S_mo_485951
import Mathlib

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_485951.main := by
  intro μ _ _
  let F := cdf μ
  have hmono : Monotone F := monotone_cdf μ
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => by
    apply continuousAt_iff_continuous_left_right.mpr
    refine ⟨?_, F.right_continuous x⟩
    have hs : ENNReal.ofReal (F x - leftLim F x) = 0 := by
      rw [← F.measure_singleton, show F.measure = μ from measure_cdf μ, measure_singleton]
    have he : leftLim F x = F x := le_antisymm (hmono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hs))
    exact continuousWithinAt_Iio_iff_Iic.mp ((hmono.continuousWithinAt_Iio_iff_leftLim_eq).mpr he)
  let J := Ioo (0 : ℝ) 1
  let A (u : J) := {x | (u : ℝ) ≤ F x}
  have hlow (u : J) : ∃ x, F x < u :=
    ((tendsto_cdf_atBot μ).eventually_lt tendsto_const_nhds u.property.1).exists
  have hA (u : J) : (A u).Nonempty := by
    obtain ⟨x, hx⟩ := (tendsto_const_nhds.eventually_lt
      (tendsto_cdf_atTop μ) u.property.2).exists
    exact ⟨x, hx.le⟩
  have hB (u : J) : BddBelow (A u) := by
    obtain ⟨x, hx⟩ := hlow u
    refine ⟨x, fun y hy => le_of_not_gt fun h => ?_⟩
    exact (not_le_of_gt hx) (hy.trans (hmono h.le))
  let Q (u : J) := sInf (A u)
  have hQmem (u : J) : Q u ∈ A u :=
    (isClosed_le continuous_const hF).csInf_mem (hA u) (hB u)
  have hFQ (u : J) : F (Q u) = u := by
    apply le_antisymm _ (hQmem u)
    by_contra! hu
    obtain ⟨y, hy⟩ := hlow u
    have hyQ : y ≤ Q u :=
      le_of_not_gt fun h => (not_le_of_gt hy) ((hQmem u).trans (hmono h.le))
    obtain ⟨z, hz, hzF⟩ := intermediate_value_Icc hyQ hF.continuousOn ⟨hy.le, hu.le⟩
    have hQz : Q u ≤ z := csInf_le (hB u) hzF.ge
    have heq : z = Q u := hz.2.antisymm hQz
    exact hu.ne' (heq ▸ hzF)
  have hQle (u : J) (x : ℝ) : Q u ≤ x ↔ (u : ℝ) ≤ F x :=
    ⟨fun h => (hQmem u).trans (hmono h), fun h => csInf_le (hB u) h⟩
  have hQstrict : StrictMono Q := by
    intro u v huv
    exact lt_of_not_ge fun hn => (not_le_of_gt (show (u : ℝ) < (v : ℝ) from huv))
      (by simpa only [hFQ] using hmono hn)
  let : StandardBorelSpace J := (measurableSet_Ioo : MeasurableSet J).standardBorel
  have hQmeas : Measurable Q := hQstrict.monotone.measurable
  refine ⟨Q, hQmeas.measurableEmbedding hQstrict.injective, ?_⟩
  let val : J → ℝ := Subtype.val
  let U := volume.comap val
  have hval : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe measurableSet_Ioo
  let : IsProbabilityMeasure U := ⟨by
    rw [hval.comap_apply, image_univ, Subtype.range_coe, Real.volume_Ioo]
    norm_num [J]⟩
  change U.map Q = μ
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hQmeas measurableSet_Iic, hval.comap_apply, ← ofReal_cdf μ x]
  have hset : val '' (Q ⁻¹' Iic x) = Ioo (0 : ℝ) 1 ∩ Iic (F x) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, (hQle v x).mp hv⟩
    · intro hu
      exact ⟨⟨u, hu.1⟩, (hQle _ x).mpr hu.2, rfl⟩
  rw [hset]
  have hae : ((Ioo (0 : ℝ) 1 ∩ Iic (F x)) : Set ℝ) =ᵐ[volume] Ioc 0 (F x) := by
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy
    change (y ∈ Ioo 0 1 ∧ y ≤ F x) = (0 < y ∧ y ≤ F x)
    apply propext
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, lt_of_le_of_ne (h.2.trans (cdf_le_one μ x)) hy⟩, h.2⟩⟩
  rw [measure_congr hae, Real.volume_Ioc, sub_zero]
